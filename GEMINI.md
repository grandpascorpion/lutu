# Lutu — Master Architectural & Operational Specification (`GEMINI.md`)

This document is the authoritative specification for the **Lutu** programming language, symbolic evaluator, and **Lutu Studio Pro** Web Audio / A/V Studio environment. All architectural invariants are organized by domain below.

---

## 1. Core Operational & Workflow Rules

1. **Mandatory Consultation**: Always consult this master `GEMINI.md` file before beginning to answer a question in any conversation.
2. **Response Timestamp**: Always print out the current timestamp (`YYYYMMDD:HH:MM:SS`) at the very beginning of every response.
3. **Single-Backup-Per-Response Rule**: Always back up a text file before editing or removing it (e.g., `x.txt` $\to$ `x.txt.bak.20260815:07:18:25`). Back up each modified file only **once** within a single response.
4. **File Rename Logging**: Whenever renaming a file, always add an entry in a `README` file in the destination directory indicating that file `"x"` has been renamed to `"y"`.
5. **Silent Background Scripts**: Do not output any message in the chat when scheduled or background status report scripts finish on disk. Output a response to the user only when the user explicitly asks a question or requests an update in chat.
6. **Population Completion Restraint**: Do not state that all terms for $n \le 1\text{M}$ have been populated or 100% completed in responses unless explicitly requested by the user.
7. **Proactive Automated Testing**: Be proactive with testing and ensure everything works retroactively. Any code change must be verified via automated tests before presenting it to the user.
8. **HTML Structural & Tag Balance Verification**: Before announcing that any layout change has been completed successfully, verify the structural validity and tag balance of the HTML.
9. **Post-Test Audio Artifact Cleanup**: Always kill and clean up any audio processes, test runners, headless browsers, or audio contexts (e.g. terminating headless Chrome via `pkill -f "Google Chrome.*--headless"`, terminating test scripts, and purging/closing AudioContexts) immediately after testing the Lutu site and before announcing any fix or upgrade as complete, guaranteeing that no phantom audio or orphaned background processes linger on the host system.

---

## 2. Lutu Language, Algebra & Symbolic Evaluator (`src/LutuDefines.hs`, `src/LutuMorphemes.hs`, `src/LutuState.hs`, `src/LutuSimplify.hs`)

### 2.1 Core Digit, Power & Hyperoperation System
Lutu expressions are constructed from consonant-vowel-final morphemes (`TokenShape`: `CV`, `CVV`, `CVF`, `CVVF`, `CVVV`, `CVVVV`):
- **Base-10 Digits (`CV` / `CVF` / truncated `C`)**:
  - Single-vowel digits (`a` / `u` / `e` / `i` / `o` / `A` / `U` / `E` / `I` / `O` depending on series):
    - `1` (`k`), `2` (`d`), `3` (`s`), `4` (`p`), `5` (`m`), `6` (`n`), `7` (`h`), `8` (`g`), `9` (`b`).
  - Powers of 10 (`j<v>`): `ja` ($10^1$), `ju` ($10^6$), `je` ($10^2$), `ji` ($10^3$), `jo` ($10^9$), `jA` ($10^4$), `jU` ($10^5$), `jE` ($10^7$), `jI` ($10^8$), `jO` ($10^{10}$).
- **Hyperoperations (`VHO [Value] Value`)**:
  - A trailing truncated consonant or final consonant specifies the hyperoperation level applied across pending values on `workingSeq` (or `y<v>` for explicit hyperoperation indices: `+` ($1$), `*` ($2$), `^` ($3$), `^^` ($4$), `^^^` ($5$), etc.).

### 2.2 Array Notations: Graham (`jy`), BEAF / Legion (`by`, `dy*`, `ry*`, `ly*`, `ny*`, `xy*`, `po`), and Bird's Array Notation (`hy*`)

#### A. Graham's Function & Graham Array (`jy` / `jy<C><V><F>`)
- **`jy`**: Unary or multi-argument Graham operator (`VArNo xs Graham`), where `jy` on a single argument $n$ produces $g_n$ (e.g., `jyBan` $\to$ `g64`).

#### B. Bowers' Exploding Array Function (BEAF) & Dimensional / Legion Arrays (`VArNo xs BEAF`, `VLegn`)
- **Linear Array (`by`)**:
  - Wraps the current `workingSeq` (requiring $\ge 4$ entries for a linear array without dimensional separators, all $> 0$, with no trailing `1`) into a linear Bowers/Bird array `{a, b, c, d, ...}`.
  - *Examples*:
    - `manbApasanby` $\to$ `{56, 9, 4, 36}`
    - `jyBanjyManjyBankoby` $\to$ `{g64, g96, g56, 96}`
- **Vowel-to-Level Mapping (`legionLevelVowels`)**:
  - All dimensional (`hy*`, `dy*`, `ry*`), legion (`ly*`, `ny*`), and `X`-operator (`xy*`) morphemes share the 10-vowel level table:
    - `'e' = 1`, `'u' = 2`, `'a' = 3`, `'i' = 4`, `'o' = 5`, `'E' = 6`, `'U' = 7`, `'A' = 8`, `'I' = 9`, `'O' = 10`.
- **Symbolic BEAF Dimensional Separators (`dy*`, `ry*`)**:
  - `dy` pushes `/` (`(1)` row separator); `dy<v>` (`u`..`O`, level 2..10) pushes `\`, `|`, `━`, `/⁵`..`/¹⁰`; `dy<v1><v2>` pushes `c` copies of level `l` separator (with vowel alternation `v2 = 'y'` when `v1 == v2`); `dyY` / `dyY<v>` pulls `level` from `workingSeq`; `ry` / `ry<v>` pulls `count` from `workingSeq` for a fixed level; `ryY` pulls `(level, count)` from `workingSeq`.
  - *Examples*:
    - `manbAdy` $\to$ `{56, 9 / 2}`
    - `manbAdyu` $\to$ `{56, 9 \ 2}`
    - `manbAdyuy` $\to$ `{56, 9 \\ 2}` (multiple consecutive symbolic BEAF separators of the same level via count vowel)
    - `manasapry` $\to$ `{5, 6 /₁₄ 2}`
- **Legion Operators (`ly*`, `ny*`), `X`-Structures (`xy*`), and Polynomial (`po`)**:
  - `ly` / `ly<v>` / `ly<v1><v2>` / `lyY` / `ny` / `ny<v>` / `nyY` construct legion operators (`&`, `@`, `%`, `#`, `&⁵`, etc.).
  - `xy` / `xy<v>` / `xy<v1><v2>` / `xy<v1><v2><v3>` / `xyY` construct `X` dimensional terms on the LHS of a legion operator.
  - `po` constructs base-`X` polynomials from digits on `workingSeq`.
  - *Examples*:
    - `pavaly` $\to$ `4 & 4`
    - `datasapoju` $\to$ `(2X² + 3X + 1) & 1,000,000`
    - `xyUIAmanlavy` $\to$ `(8X ⁵↑ 9) & 568`

#### C. Chris Bird's Array Notation (`hy*` — `VSep [Value]`, `VArNo xs BAN`)
Lutu implements the multi-dimensional, hyper-dimensional parenthesized separator, and nested array tiers of **Chris Bird's Array Notation (BAN)** via its dedicated **`hy*`** morpheme family and `BAN` array type constructor (`buildByrdSeparatorMorphemes` in `src/LutuMorphemes.hs`, `evalSeparator`, `evalByrdParamSeparator`, and `concludeSeparatorSubexpression` in `src/LutuState.hs`, and `formatVSep` in `src/LutuRevEng.hs`):
- **AST Representation & First-Class Type**:
  - `data ArrayNotationType = Graham | BEAF | BAN`.
  - `VSep [Value]` represents a Bird parenthesized separator `(s_1, s_2, ..., s_k)` or nested array `[A]` inside `VArNo [Value] BAN`, rendered without commas around the separator inside `{...}` (e.g., `{a, b (1) c}` or `{a, b [2, 3 [1] 4] 2}`).
- **Syntactic Disambiguation & Structural Classification (Option 1 Standard)**:
  - **Bowers' BEAF Trimensional / Tetrational Separators**:
    - Nested separators across the trimensional and tetrational groups **always use nested parentheses** `((...)...)`, e.g., `goduplexulus = {10, 100 ((100) 1) 2}`, `trimentri = {3, 3 ((0,1) 1) 2}`, and `gotriplexulus = {10, 100 (((100) 1) 1) 2}`.
    - BEAF never uses square brackets. In Lutu, when a subexpression begins directly with an inner separator (e.g. `VSep [100]`), it is classified as a BEAF trimensional separator, rendered as `((100) 1)`, and the enclosing array is typed as `BEAF`.
  - **Bird's BAN Nested Array Notation (Nested Brackets & Recursive Nesting Standard)**:
    - Nested array separators in BAN **always use square brackets** `[ A ]` (e.g., `{56, 2 [2, 3 [1] 4] 2}`, `[ 1 [1] 2 ]`, `[ 1 [1 [1] 2] 2 ]`).
    - Inside nested arrays, all inner separators consistently use square brackets (e.g. `[1]`, `[2]`, `[1, 2]`) matching Chris Bird's original nested array convention, while non-nested arrays retain parentheses `(1)`, `(2)`, `(1000000, 96)` so that at the multidimensional level they appear as standard BEAF expressions.
    - **Recursive Arbitrary Depth Nesting**: Supports arbitrary levels of nested array separators inside separators (e.g. 2-nested `[1 [1 [1] 2] 2]`, 3-nested `[1 [1 [1 [1] 2] 2] 2]`). An array $A$ inside a nested separator requires $\ge 1$ entry before any inner separator (e.g., `1` in `[1 [1] 2]`), while the top-level array requires $\ge 2$ entries before any separator.
    - **Phonotactic Consonant Alternation for Closers**: When closing consecutive subexpressions (e.g., nested `hY` closers), consecutive tokens cannot begin with `'h'`; the alternating closer `vY` is used (e.g. `mandASaVahyvYhY` $\to$ `{56, 2 [1 [1 [1] 2] 2] 2}`).
    - **Asymptotic Dominance Ordering Standard**:
      - Separators are strictly ordered by fast-growing asymptotic dominance:
        $$(1) \prec (2) \prec \dots \prec (s_1, s_2) \prec [1] \prec [2] \prec [1 [1] 2] \prec [1 [1 [1] 2] 2]$$
      - In array comparisons (`compareValues`), an array with a strictly more dominant separator dominates any array with a weaker separator regardless of base/entry magnitude (e.g. $\{1000, 1000 (1000) 2\} \prec \{3, 3 (1, 2) 2\} \prec \{3, 3 [1 [1] 2] 2\}$).
    - **Formal BAN Reduction Engine (Rules 1–3 & Small Array Evaluation)**:
      - **Rule 3 (Second-entry 1)**: Any array with second entry 1 immediately collapses to the base $a$: $\{a, 1 (s) \dots\} = a$ and $\{a, 1 [A] \dots\} = a$ (e.g. `mansAhy` $\to$ $56$).
      - **Small Array Evaluations ($\le UB$)**: Small arrays with bounded arguments evaluate to exact integers within upper bound ($UB$): $\{2, 3 (1) 2\} = 2 \uparrow\uparrow 3 = 16$, $\{2, 4 (1) 2\} = 2 \uparrow\uparrow 4 = 65,536$, $\{3, 2 (1) 2\} = 3 \uparrow\uparrow 2 = 27$, and $\{2, 2 (s) 2\} = 4$ for all dimensional separators $(s)$. Array expressions exceeding $UB$ or possessing shorter direct representations remain in exact canonical symbolic form.
  - **Flat Coordinate Lists**:
    - When a subexpression contains a flat list of numbers (e.g., `(1000000, 96, 36)` via `manbAJubantAnhY`), it renders with single parentheses `(...)`.
  - **Disjoint Invariant**:
    - Because BEAF nested separators start with double parentheses `((` while BAN nested separators start with brackets `[`, the notations are structurally disjoint and fully automated under `hY` without requiring distinct opening/closing morphemes.
- **Morpheme Variants & Optimality Rules**:
  1. **`hy` (Default Row Separator `(1)`)**:
     - Pushes `VSep [VInt 1]` $\to$ `(1)`. (`hye` is rejected as suboptimal).
  2. **`hy<v>` (Single-Entry Dimensional Separator `(n)`, $n \in \{2..10\}$)**:
     - Uses `legionLevelVowels` for $n \ge 2$ (`hyu` = `(2)`, `hya` = `(3)`, `hyi` = `(4)`, `hyo` = `(5)`, `hyE` = `(6)`, `hyU` = `(7)`, `hyA` = `(8)`, `hyI` = `(9)`, `hyO` = `(10)`).
  3. **`hy<v1><v2>` (Two-Entry Hyper-Dimensional Separator `(l_1, l_2)`, $l_1 \in \{1..10\}, l_2 \in \{2..10\}$)**:
     - Pushes `VSep [VInt l1, VInt l2]` $\to$ `(l1,l2)` (e.g., `hyua` $\to$ `(2,3)`, `hyeu` $\to$ `(1,2)`).
     - Enforces vowel alternation to `'y'` when $l_1 = l_2$ (e.g., `hyuy` $\to$ `(2,2)`, while `hyuu` is rejected as suboptimal).
     - Rejects trailing `'e'` (`1`) as suboptimal because `(c, 1) = (c)` in BAN (e.g., `hyue` is rejected in favor of `hyu`).
  4. **`hy<v1><v2><v3>` (Three-Entry Hyper-Dimensional Separator `(l_1, l_2, l_3)`, $l_1, l_2 \in \{1..10\}, l_3 \in \{2..10\}$)**:
     - Pushes `VSep [VInt l1, VInt l2, VInt l3]` $\to$ `(l1,l2,l3)` (e.g., `hyuai` $\to$ `(2,3,4)`, `hyuyu` $\to$ `(2,2,2)`, `hyauy` $\to$ `(3,2,2)`).
     - Enforces vowel alternation (`v1 == v2` $\to$ `[v1, 'y', v3]`; `v2 == v3` $\to$ `[v1, v2, 'y']`) and rejects trailing `'e'` (`1`) as suboptimal.
  5. **`hyY` (Parametric Bird Separator `(N)`)**:
     - Consumes the preceding value `param` on `workingSeq` (requiring at least 2 preceding array entries) and replaces it with `VSep [param]` $\to$ `(param)` for $N > 10$ or symbolic expressions. Using `hyY` with an integer $N \le 10$ is rejected as suboptimal in favor of `hy` / `hy<v>`. Using `hyYe` is rejected as suboptimal in favor of `hyY`.
  6. **`hyY<v>` Removal & Deprecation Standard**:
     - `hyY<v>` argument overloading (`hyYu`, `hyYa`, etc.) is rejected as suboptimal in favor of subexpressions terminated with `hY`.
  7. **`hY` / `vY` (Subexpression-Delimited Bird Separator Closer & Optimal Capitalized Opener Standard)**:
     - Concluded by `hY` (or `vY` under phonotactic consonant alternation after `'h'`).
     - Supports both multi-parameter coordinate lists `(p_1, p_2, ...)` and nested arrays `[A]` in Bird's Array Notation (rendered in BAN square brackets `[...]`, e.g. `[2, 3 [1] 4]`, `[1 [1] 2]`).
     - **Capitalized Opener Preference**: When the opening morpheme of the subexpression can be capitalized (e.g., `Ju` for $10^6$, `Da` for 2), writing the capitalized consonant directly (e.g., `manbAJubanhY`, `mandADatahypahY`) is required and enforced as optimal; explicitly writing `bo` or `vo` when capitalization is possible is rejected as suboptimal since capitalization saves 2 characters.
     - Validates that an enclosing subexpression was open (frame stack $\ge 2$), subexpression is non-empty, all terms are $> 0$, trailing `1` is omitted, small entries $\le 10$ are written via `hy*`, and the parent frame contains $\ge 2$ array entries.
  8. **`gY*` / `hY*` & `gY` (Chris Bird's Beyond Nested Arrays I–V Hyperseparators & Angle Brackets Standard)**:
     - **Angle-Bracket Closer `gY`**:
       - Vowel-less `gY` concludes an open angle-bracketed separator subexpression `⟨A⟩` (e.g. `manbAJugY` $\to$ `{56, 9 ⟨1000000⟩ 2}`, `manbATagY` $\to$ `{56, 9 ⟨3⟩ 2}`).
       - Alternates to `vY` when preceded by a token beginning with `'g'`.
     - **1-Hyperseparator $\backslash$ (Backslash — BNA I) via Base `gY`**:
       - Morpheme `gYe` (alternating `vYe`): 1 backslash `\` (`VHyperSep '\\' 1`).
       - Morpheme `gYu` (alternating `vYu`): 2 backslashes `\\` (`VHyperSep '\\' 2`).
       - Morpheme `gY<v>`: count of backslashes using `legionLevelVowels`.
       - Top-level shorthand: `manbAgYe` $\to$ `{56, 9 \ 2}` (Chris Bird's shorthand for `{56, 9 [1 \ 2] 2}`).
       - Inside nested array: `mandASagYehY` $\to$ `{56, 2 [1 \ 2] 2}`.
     - **2-Hyperseparator $/$ (Forward Slash — BNA II) via Base `hY`**:
       - Morpheme `hYe` (alternating `vYe`): 1 forward slash `/` (`VHyperSep '/' 1`).
       - Morpheme `hYu` (alternating `vYu`): 2 forward slashes `//` (`VHyperSep '/' 2`).
       - Morpheme `hY<v>`: count of forward slashes using `legionLevelVowels`.
       - Top-level shorthand: `manbAhYe` $\to$ `{56, 9 / 2}`.
       - Inside nested array: `mandASahYevY` $\to$ `{56, 2 [1 / 2] 2}` (alternating closer `vY` after `hYe`).
     - **Hyperseparator Display & Subscripting Invariant (No Subscripts for Less Than Four Slashes Standard)**:
       - For counts less than four (counts 1–3), no subscripts are used: render as repeated slashes `\`, `\\`, `\\\` and `/`, `//`, `///`.
       - For counts of four or greater (counts $\ge 4$), slashes are formatted with a single slash followed by Unicode subscript numbers: `\₄`, `\₅`, ..., `\₁₀`, `\₁₄` and `/₄`, `/₅`, ..., `/₁₀`, `/₁₄`.
      - **Parametric Hyperseparator Subscripts for $N > 10$ (`gYy`, `hYy`, and Alternating `vYy` — No CVC Morphemes & Vowel Alternation Standard)**:
        - To eliminate consecutive duplicate vowels (`YY`) while strictly maintaining the foundational Lutu invariant that **there are no CVC morphemes** (all multicharacter morphemes end in vowels: `CV`, `CVV`, `CVVV`, `CVVVV`), parametric hyperseparators use the `CVV` shape ending in distinct vowel `'y'`: **`gYy`** (1-hyperseparator $\backslash$) and **`hYy`** (2-hyperseparator $/$) for arbitrary count $N > 10$.
        - **Phonotactic Alternation Standard (`vYy`)**:
          - When alternating after a token beginning with `'g'` or `'h'`, the alternating form is **`vYy`** (e.g. `gY` followed by a hyperseparator).
          - Non-morphemic CVC sequences such as `vYv` are not valid morphemes in Lutu and are rejected during parsing / lexical lookup as unknown morphemes or consecutive consonant violations rather than as suboptimal forms.
        - Subscripts $\le 10$ using `gYy` / `hYy` are rejected as suboptimal in favor of `gY<v>` / `hY<v>`.
        - Tokens with consecutive duplicate vowels `gYY`, `hYY`, `vYY` are disallowed and explicitly rejected with suboptimality error messages directing the user to `gYy`, `hYy`, or `vYy`.
     - **Reserved `-q` Standard**:
       - Suffix `-q` is reserved for "to equal" and is not used for hyperseparators.
     - **Asymptotic Dominance Ordering**:
       - Separator hierarchy: $(1) \prec \dots \prec [1] \prec \dots \prec [1 [1] 2] \prec \backslash \prec \backslash\backslash \prec / \prec // \prec \langle 3 \rangle \prec \dots \prec \langle A \rangle$.
     - **Evaluations**:
       - Rule 3 Base reduction: $\{a, 1 \backslash \dots\} = a$ (e.g. `mansAgYe` $\to$ $56$).
       - Small array evaluations: $\{2, 2 \backslash 2\} = 4$, $\{2, 2 / 2\} = 4$, $\{2, 2 \backslash\backslash 2\} = 4$, $\{2, 2 // 2\} = 4$.
- **Automatic Array Inference, Implicit Trailing `2` & Consecutive Separator Validation**:
  - Whenever at least one Bird separator (`VSep`) appears in `workingSeq`, Lutu automatically wraps the sequence into `VArNo ... BAN` at the end of the expression without requiring a trailing `by` (and rejects a trailing `by` as redundant). Dimensional BEAF separators (`VLegn False`) automatically wrap into `VArNo ... BEAF`.
  - At least two array entries (base $a$ and prime $b$) must precede the first separator (`{a, b (c) ...}`).
  - In Bird's Array Notation, consecutive `VSep` separators without an intervening array entry (e.g., `manbAhyuvy` $\to$ `{56, 9 (2) (1) 2}`) are disallowed; an explicit entry must appear between separators (whereas in BEAF, multiple identical symbolic separators like `\\` are represented as a single `VLegn` token with count $>1$ via `dy<v1><v2>` / `ry*`).
  - If an expression ends directly with a separator (`hy*` or `dy*`/`ry*`), Lutu automatically appends a trailing `2` (`{a, b (c) 2}`). Explicitly writing `da` (`2`) immediately after a final separator is rejected as suboptimal.
- **Concrete Usage Examples**:
  - `manbAhy` $\to$ `{56, 9 (1) 2}` (`man` = $56$, `bA` = $9$, `hy` = `(1)`, implicit trailing `2`)
  - `manbAhyu` $\to$ `{56, 9 (2) 2}` (`hyu` = `(2)`, implicit trailing `2`)
  - `manbAhysan` $\to$ `{56, 9 (1) 16}` (`hy` = `(1)`, explicit entry `san` = $16$)
  - `manbAhyua` $\to$ `{56, 9 (2,3) 2}` (2-entry Bird separator `(2,3)`)
  - `manbAhyuy` $\to$ `{56, 9 (2,2) 2}` (2-entry Bird separator `(2,2)` with vowel alternation `'y'`)
  - `manbAhyuai` $\to$ `{56, 9 (2,3,4) 2}` (3-entry Bird separator `(2,3,4)`)
  - `manbAhyuyu` $\to$ `{56, 9 (2,2,2) 2}` (3-entry Bird separator `(2,2,2)` with vowel alternation `'y'`)
  - `manbAjuhyYban` $\to$ `{56, 9 (1000000) 96}` (`ju` = $10^6$ consumed by `hyY` to form `(1000000)`, followed by `ban` = $96$)
  - `manbAjubanhyYu` $\to$ `{56, 9 (1000000,96) 2}` (2-parameter separator `(1000000,96)` pulled via `hyYu`)
  - `manbAjubankotanhyYa` $\to$ `{56, 9 (1000000,96,36) 2}` (3-parameter separator `(1000000,96,36)` pulled via `hyYa`)
  - `manbAJubanhY` $\to$ `{56, 9 (1000000,96) 2}` (Subexpression opened by capital consonant `Ju` and closed by `hY`)
  - `mandAVatahypahY` $\to$ `{56, 2 [2, 3 [1] 4] 2}` (Nested array separator `[2, 3 [1] 4]` with optimal capitalized opener `Vata...hY`)
  - `mandAbodatahypahY` $\to$ rejected as suboptimal in favor of `mandAVatahypahY`
  - `mandASaVahyvYhY` $\to$ `{56, 2 [1 [1 [1] 2] 2] 2}` (2-nested recursive array separator `[1 [1 [1] 2] 2]` with alternating closers `vYhY`)
  - `manbAvodatahypahY` $\to$ `{56, 9 [2, 3 [1] 4] 2}` (Nested array separator with consonant alternation `vo` after `bA`, closed by `hY`)
  - `manbAhybAhy` $\to$ `{56, 9 (1) 9 (1) 2}` (multiple Bird separators separated by entry `9`)
  - `manbAgYe` $\to$ `{56, 9 \ 2}` (1-hyperseparator shorthand)
  - `manbAhYe` $\to$ `{56, 9 / 2}` (2-hyperseparator forward slash shorthand)
  - `mandASagYehY` $\to$ `{56, 2 [1 \ 2] 2}` (nested array with 1-hyperseparator)
  - `mandASahYevY` $\to$ `{56, 2 [1 / 2] 2}` (nested array with 2-hyperseparator and alternating closer `vY`)
  - `manbAJugY` $\to$ `{56, 9 ⟨1000000⟩ 2}` (angle-bracketed separator subexpression)
  - `manbAgYa` $\to$ `{56, 9 \\\ 2}` (3 backslashes)
  - `manbAgYi` $\to$ `{56, 9 \₄ 2}` (subscripted 4-backslash hyperseparator)
  - `manbAhYa` $\to$ `{56, 9 /// 2}` (3 forward slashes)
  - `manbAhYi` $\to$ `{56, 9 /₄ 2}` (subscripted 4-forward-slash hyperseparator)
  - `manbAsapgYy` $\to$ `{56, 9 \₁₄ 2}` (parametric 14-backslash hyperseparator)
  - `manbAsaphYy` $\to$ `{56, 9 /₁₄ 2}` (parametric 14-forward-slash hyperseparator)

### 2.3 Symbolic Upper Bound (`UB`)
- Entering a pure integer in the REPL (e.g., `1000000`) updates the symbolic evaluation upper bound (`UB`) without altering ongoing audio playback.
- Values exceeding `UB` transition smoothly into exact symbolic notation, rendered in the web UI with `<sup class="lutu-sup">` superscripts.

---

## 3. Web Interface, REPL & Command Grammar (`src/LutuWeb.hs`)

### 3.1 REPL Command Dispatch
Commands entered into the REPL input box are recognized both **with or without a leading colon (`:`)**:
- **Prompt Directory & Favorites**:
  - `:list`, `list`, `:prompts`, `:list window`: Opens the standalone **Special Prompt Directory** window with category tabs, real-time search filter, and one-click track creation.
  - `:favorites`, `favorites`, `:faves`, `faves`, `:favs`, `favs`: Opens the Special Prompt Directory directly to the **Favorites** tab.
  - `:addfave <items>` / `:addfav <items>` / `addfave <items>` / `addfav <items>`: Adds one or more items to persistent Favorites (`localStorage`). Multiple items can be supplied on a single line separated by commas (e.g. `:addfave albini28, manbAhy, :passing35`) or whitespace (e.g. `:addfave albini 28 manbAhy :passing 35`), or via chained commands (`:addfave albini28, :addfave manbAhy`). Supports prompts with space-separated or concatenated seeds (`:albini 28`, `albini28`, `:passing35`) as well as full Lutu language expressions (`lutu`, `manbAhy`, `datasapoju`).
  - `:delfave <items>` / `:delfav <items>` / `delfave <items>` / `delfav <items>`: Removes one or more items from persistent Favorites using the same single-line multi-item comma/space syntax.
  - **Track Mixer Integration**: Each active track strip in the A/V Studio mixer includes an interactive favorite star button (`⭐` / `☆`) next to track rename to instantly save or remove the active track (prompt or Lutu expression) in persistent Favorites.
  - **Favorites Audition & Track Addition**: In both the modal and standalone `/list` directory, favorite Lutu expressions feature dedicated auditioning (`▶ Aud`) via analog synthesizer notes and one-click DAW multi-track generation (`➕ Add`).
- **Audio & Studio Transport Commands**:
  - `:pause`, `pause`, `:p`, `:resume`, `resume`: Toggles global audio engine pause/resume (`togglePauseAudioEngine`). While paused (`isAudioPaused === true`), typing `:list` or any other REPL command, adding tracks, opening modals (`A/V Studio`, `Master FX`, `Visualizer`), or adjusting sliders must **never** call `audioCtx.resume()` or take the audio engine off pause; only an explicit unpause action resumes `audioCtx`.
  - `:purge`, `purge`: Stops all active tracks, disconnects all active voices, and clears the mixer (`purgeAllSongs`).
  - `:restart`, `restart`, `:r`, `r`: Restarts all active tracks synchronized from Measure 1, Beat 1 (`restartAllSongs`).
  - `:unmuteall`, `unmute all`: Unmutes all tracks in the mixer (`unmuteAllTracks`).
  - `:flipmute`, `flip mute`: Inverts the mute state of every track (`flipMuteAllTracks`).
  - `:playall`, `play all`: Ensures all tracks are playing and unmuted (`playAllTracks`).
  - `:flipplay`, `flip play`: Inverts the play/mute state across tracks (`flipPlayTracks`).
  - `:backwardimport`, `backwardimport`: Toggles reverse track ordering when importing/appending projects (`toggleBackwardTrackImportOrder`).
  - `:audio <path>`, `:loadwav <path>`, `:audiotrack <path>`: Loads a local WAV/MP3/OGG/FLAC audio file as an independent DAW track (`loadAudioTrackFromPath`).
- **FX Clean & Reset Commands (Rule 165)**:
  - `clean`, `:clean`, `clean master`, `clean all`, `clean track <N|name>`: Turns all 12 FX toggle buttons **OFF** (`active: false`) on the target rack(s) while preserving current slider parameter values.
  - `reset`, `:reset`, `reset master`, `reset all`, `reset track <N|name>`: Resets all 12 FX modules to **ON** (`active: true`) and zeroes all effect levels (`0`), EQ bands (`0 dB`), and sends (`0%`).
- **Visualizer Easter Egg Commands**:
  - `:hat`: Activates Waves mode (if off) and immediately spawns the floating stick figure in a white inner tube wearing a hollow top hat (`spawnLittleManWithHat`), which he tips as he floats past the center of the screen.
  - `:lochness`, `:nessie`: Activates Waves mode (if off) and immediately spawns the horizontally swimming Loch Ness sea monster (`spawnSeaMonster`) with undulating humps and a ducking head clipped at the waterline.

### 3.2 Expression Cache Purge on Master Window Close (Rule 177 §3)
- Closing any master Lutu window (`Master Studio` modal, `Master FX` window, or browser tab unload) automatically purges both the backend expression cache (`POST /api/purge-cache`) and the frontend expression cache (`purgeExpressionCache`).

---

## 4. A/V Studio, Mixer & Track Invariants (Rule 177)

### 4.1 Default-Zero Tempos, Muted Track Zero Standard & Rhythmic Track Default Tempo Sync Invariant (Rule 177 §2 & Rule 184)
- **Master & Track Tempo Default**: Master tempo and new track tempo default to **`0 BPM`** (`masterBpmValue = 0`).
- **Muted Track Creation Standard**: Every newly added track (from a Lutu expression, a special prompt, `:reacto`, or `:audio`) initializes strictly in **MUTE mode** (`isMuted: true`) with:
  - Volume: `layerGain = 0.0`, `volumeMult = 0.0` (0%).
  - Speed & Tempo: `speedMult = 0.0` (0%), `bpm = 0`.
  - Underlying reference defaults stored in `baseGain = 0.80` and `baseBpm = 60`.
- **Audible Unmute Restoration**: When a user unmutes a track whose `layerGain`, `speedMult`, or `bpm` is still at its initial `0.0` / `0` muted default, the mixer automatically restores audible defaults (`layerGain = 0.80`, `volumeMult = 1.0`, `speedMult = 1.0`, `bpm = baseBpm || 60`) so unmuting immediately produces sound without requiring manual slider adjustments first.
- **Rhythmic Track Default Tempo Sync Invariant (`60 BPM` — Rule 184)**:
  - The default audible tempo of every rhythmic track and every rhythmic special prompt synthesizer (including `:albini`, `:kerosene`, `:passing`, `:bigblack`, `:shellac`, `:tdream`, `:halleluwah`, `:neu`, `:tee`, `:autobahn`, `:neubauten`, `:coil`, `:ondesmartenot`, `:waterphone`, `:lee_perry`, `:silver_apples`, `:shortwave`, `:drwho`, `:cabaret_voltaire`, `:very_friendly`, `:moroder`, `:walkingbass`, `:djent`, `:ipanema`, `:techno`, `:mary`, and Lutu expression layers) must sync 1:1 with the default master tempo (**`60 BPM`**).
  - No rhythmic synthesizer or seed configuration may hardcode an elevated internal base BPM (e.g., 108–152 BPM) that causes the track's beat/step clock to run faster than `60 BPM` when unmuted at default tempo (`60 BPM`, `tempoFactor = 1.0`). At `60 BPM` (`tempoFactor = 1.0`), 1 quarter note equals `1.0s` and 1 sixteenth step equals `0.25s` (`60.0 / (60.0 * 4.0)`).

### 4.2 Pitch, Cents, Sync P/T & Spring-Loaded Pitch Bend (Rule 177 §4)
- **Pitch in Cents**: Master and Track Pitch sliders operate in **cents** (`-2400` to `+2400` cents, $\pm 2$ octaves).
- **Sync P/T (`syncPitchTempo`)**: When enabled on Master or a Track, changing Pitch (cents), Tempo (BPM), or Speed automatically scales the linked parameters proportionally via $2^{\Delta\text{cents}/1200}$.
- **Spring-Loaded Pitch Bend Wheel**: The Pitch Bend control (`-200` to `+200` cents) in Track FX automatically springs back to `0` cents upon release (`pointerup`, `mouseup`, `touchend`), smoothly resetting oscillator detune to `0`.

### 4.3 13-Inch Laptop Responsive Modal Geometry
- Both the **Master FX** and **Track FX** modals use a compact, responsive multi-column layout (`max-width: 96vw`, `max-height: 92vh`, compact padding and slider heights) so all 12 FX modules, Auto-Pan/Auto-Vol/Auto-Speed modulators, and the **5-Band Parametric EQ** (`60Hz`, `250Hz`, `1kHz`, `3.5kHz`, `10kHz`) fit cleanly on a 13" laptop screen (`1280x800` / `1440x900`) without clipping.

### 4.4 Audio Track Import & Volume Gain/Reduction
- **A/V Studio Audio Import Modal (`audioImportTrimModal`)**:
  - Provides start/end trim slice inputs, speed control (`1%..800%`), backward slice extraction toggle, and dedicated **Volume Gain/Reduction** control (`0%..400%`, default `100%` / `0.0 dB` / `1.00x`).
  - **Laptop Geometry & Compact Buttons**: Designed for 13" laptop screens (`max-height: 92vh`, `overflow-y: auto`, compact vertical gaps), with narrowed single-line preset buttons (`25%`, `50%`, `75%`, `100%`, `150%`, `200%`, `400%`), condensed speed presets, and streamlined transport buttons (`▶ Preview`, `⏹ Stop`, `Cancel`, `➕ Import Track`) to ensure all controls and footer buttons remain fully in view without requiring scrolling.
  - Slice audition (`▶ Preview`) routes through an active `audioTrimPreviewGainNode` so slider adjustments and presets are auditioned dynamically in real time.
  - Confirmed audio tracks store `audioGainMult` and `audioVolumePct`, applying real-time intrinsic buffer scaling across both bit-perfect (1:1) and granular WSOLA time-stretching playback engines, and persisting across track cloning, undo, and project save/load.

---

## 5. Master & Track FX Rack Architecture (Rule 177 §1 & §5)

### 5.1 Effect Toggle Default-On & Dual-State Illumination Invariant
1. **All 12 Effect Modules Default to ON with Zero Levels**:
   - Across both Master FX and Track FX, all 12 effect modules (**Flanger**, **Bitcrusher**, **Ring Modulator**, **Wah**, **Moog**, **Tape**, **Phaser**, **Chorus**, **Vibrato**, **Tremolo**, **Distortion**, **Overdrive**) initialize to **ON** (`active: true`) with all effect levels (`mix`, `depth`, `drive`, `amount`, `resonance`, `cutoff`) set to **`0`**.
2. **Dual-State Button Illumination**:
   - When **ON** (`active: true`), the effect power button is illuminated in phosphor green (`.active`).
   - When clicked to turn **OFF** (`active: false`), the button illuminates in a distinct visible OFF state (`.off`), and toggling an effect never overwrites its existing slider values.
3. **Effects Profile Save & Load (Rule 177 §5)**:
   - Both Master FX and Track FX headers include **Save Profile** and **Load Profile** buttons to export and import complete 12-module + EQ + Auto-Modulator effect racks as JSON files.

### 5.2 Audio Engine Stability, True-Bypass & Polyphony Protection
1. **Single Canonical Track Subgraph**: Every track's Web Audio graph is constructed once through a unified setup pipeline with consistent node property names across creation, FX updates, project load, and track undo/restore.
2. **True Bypass When Muted or Zero-Mix**:
   - While UI state remains `active: true` at zero level per Rule 177, any effect whose effective wet mix/drive/depth is `0` (or `active: false`) keeps its wet path silenced and its LFO idled, and muted tracks gate signal at the input node so idle/muted tracks do not waste CPU or accumulate filter noise.
3. **Filter & Feedback Safety Clamping (`NaN` Prevention)**:
   - All `BiquadFilterNode` frequencies are strictly clamped to $[20\text{ Hz}, \min(20000\text{ Hz}, 0.45 \times f_s)]$, `Q` values are clamped to finite safe bounds ($[0.1, 18.0]$), `exponentialRampToValueAtTime` targets are clamped to $\ge 0.0001$, and Wah envelope follower modulation is bounded so filter coefficients can never blow up to `NaN` or `Infinity`.
4. **Universal Voice & Subgraph Lifecycle Management**:
   - Every procedural synthesis voice registers its oscillators and intermediate filter/gain/delay subgraphs for automatic disconnection upon note completion (`stopTime`), preventing zombie node accumulation and enforcing polyphony limits (`MAX_GLOBAL_ACTIVE_VOICES = 36`, `MAX_TRACK_ACTIVE_VOICES = 6`).
5. **Cached Waveshaper Lookup Tables**:
   - Waveshaper transfer curves (`makeHardDistortionCurve`, `makeOverdriveSaturationCurve`, `makeTapeSaturationCurve`, `makeBitcrushCurve`) quantize their input parameter and cache `Float32Array` tables instead of reallocating 44,100 floats on every mouse-move event.

---

## 6. Real-Time FX Automation Recording & Replay Engine (Rule 183)

1. **Persistent Unique Track Identifier (`trackUid`)**:
   - Every track is assigned a unique monotonic integer `trackUid` (`nextTrackUidCounter++`) upon creation, preserved across Project Save/Load and Undo Remove so automation maps reliably even if tracks are deleted and recreated mid-performance.
2. **Per-Window & Global Transport Controls**:
   - **Master FX & Track FX Headers**: Provide `FX Rec` (toggle), `FX Play`, `FX Stop`, `FX Save`, and `FX Load`.
   - **A/V Studio Header**: Provides global `FX Rec All` (toggle), `FX Play All`, `FX Stop All`, `FX Save All`, and `FX Load All`.
3. **Real-Time Slider Capture & Live Manual Override (Punch-In)**:
   - When `FX Rec` is active, any slider or toggle interaction records `{ t: msOffset, target, trackUid, trackIndex, param, val }`.
   - During `FX Play`, a $25\text{ ms}$ scheduler replays events in real time. Touching or dragging any slider (`mousedown`/`pointerdown`/`touchstart`/`input`) immediately adds that parameter key to `punchedInParams`, allowing smooth live manual override for the remainder of the replay pass.
4. **Synchronized Audio + FX Recording & Timestamp Offset**:
   - The **Record Audio** modal includes an **FX Rec All (Sync)** checkbox (enabled by default). Recording with this checked captures audio and FX movements simultaneously and exports both `.wav` and `.fx.json` on Save while purging the temporary FX recording buffer.
   - **FX Load All** prompts for an optional starting timestamp (`mm:ss` or seconds), fast-forwarding all parameter states up to $t_{\text{start}}$ and beginning real-time playback immediately from that offset.

---

## 7. Procedural Sound Synthesis Engines (Rule 182)

All special prompt synthesizers support **100 deterministic seed variations (`1..100`)**, react to track/master **Volume**, **Tempo/Speed**, **Pitch (cents)**, **Scale**, **Note Pressure**, and **12-Module FX**, and adhere to the **Equal Loudness Standard (~`0.72` peak)**:
- **Vintage / Prog / Ambient / Early Industrial**:
  - `:mellotron` (`playSynthesizedMellotron`): M400 tape-frame synthesis (Strawberry Flute, 3-Violin Chamber Strings, 8-Voice Choir, Brass) with mechanical tape-frame attack chirp and wow/flutter.
  - `:frippertronics` (`playFrippertronicsLoop`): Robert Fripp dual-Revox sustaining guitar lead over modal harmonies with bounded, auto-disconnected tape-loop delay regeneration.
  - `:eno` (`playEnoAmbientLandscape`): Ambient generative tape-slowed piano/bell chords over deep analog bass drones.
  - `:shepard` (`playShepardToneGlissando`): 8-octave Gaussian-windowed infinitely rising or falling Shepard-Risset glissando.
  - `:gristleizer` (`playGristleizerSound`): Throbbing Gristle VCA/VCF square/sawtooth LFO chop and resonant sweep.
  - `:very_friendly` (`playVeryFriendlyChug`): Industrial rhythmic pulse and metallic noise modulation.
  - `:cabaret_voltaire` (`startContinuousCabaretVoltaireEngine` / `playCabaretVoltaireEarly`, aliases `:cv`, `:cabaret`, `:cabvol`, `:nagnagnag`, `:nag`, `:no_escape`, `:noescape`, `:slugging`, `:sluggin`, `:jesus`): Early Sheffield period (1976–1982) across 100 seeds — Seeds 1–17 (*Nag Nag Nag* fuzz-bass, primitive drum box, EMS Synthi AKS filter shriek & vocal formant stabs), Seeds 18–34 (*No Escape* motorik beat, fuzz-organ hook & Chris Watson shortwave ring-mod squelches), Seeds 35–51 (*Sluggin' Fer Jesus* subterranean dub-funk bassline & preacher vocal tape-cutup loops), Seeds 52–68 (*Western Works* mechanical tape splice loops), Seeds 69–84 (*Red Mecca / Landslide* EDP Wasp bass & treated clarinet/sax dissonant reed wail), and Seeds 85–100 (*2x45 / Yashar* angular post-punk industrial funk & tuned FM percussion clatter).
  - **13 Avant-Garde, Krautrock, Kosmische, Dub & Early Electronic Engines** (`startContinuousAvantPromptEngine` / `playAvantPromptSound`, all supporting seeds `1..100`):
    - `:neubauten` (`:en`, `:einsturzende`, `:kollaps`): Einstürzende Neubauten scrap-metal oil-drum thuds, amplified steel spring clangs, power-drill FM whine, and Blixa Bargeld vocal formant shrieks.
    - `:coil` (`:cl`, `:rotorvator`, `:horse_rotorvator`, `:scatology`): Ritual timpani, Fairlight/PPG octatonic/Phrygian-dominant bell chimes, backwards *Horse Rotorvator* brass swells, and *Anal Staircase* bass.
    - `:tdream` (`:tdr`, `:tangerine_dream`, `:phaedra`, `:rubycon`): Berlin School unhurried, hypnotic Moog 960 8-step analog sequencer patterns (synced to `60 BPM` default master tempo) and phase-swept Mellotron string/flute pads.
    - `:ondesmartenot` (`:om`, `:ondes`, `:messiaen`): 1928 Ondes Martenot *bague* ribbon continuous pitch glissandos, *touche d'intensité* swells, and sympathetic *Palme* / *Métallique* gong resonators.
    - `:waterphone` (`:wp`, `:waters`): Richard Waters bowed/struck inharmonic bronze rods with sloshing water resonator pitch-bends.
    - `:lee_perry` (`:lp`, `:lee_Perry`, `:black_ark`, `:king_tubby`, `:dub`): 1970s Kingston Black Ark sub-bass drop-ins, one-drop rimshots, stepped highpass skank chords, and kicked spring-reverb tank thunderclaps.
    - `:silver_apples` (`:sa`, `:oscillations`, `:simeon`): 1968 Simeon 9-oscillator telegraph lead sweeps and pulsing bass chords over Danny Taylor's tribal tom/snare rhythms.
    - `:shortwave` (`:sw`, `:numbers_station`, `:conet`, `:lincolnshire`): Cold War shortwave numbers stations (*Lincolnshire Poacher* / *Swedish Rhapsody* interval chimes, SSB heterodyne carrier whistle, ionospheric static, and spoken cipher digits).
    - `:drwho` (`:dw`, `:delia`, `:radiophonic`, `:bbc`): 1963 Delia Derbyshire BBC Radiophonic Workshop spliced tape-loop bass gallop, Jason wobbulator sine glissando, and TARDIS scrape.
    - `:tee` (`:kw`, `:kraftwerk`, `:transeurope`): 1977 Kraftwerk *Trans-Europe Express* metallic rail-clatter rhythm, Synthanorma 16-step bass sequence, and Vako Orchestron choir motif.
    - `:halleluwah` (`:hallewah`, `:can`, `:tago_mago`, `:vitamin_c`, `:hal`): 1971 Can Jaki Liebezeit laid-back funk-mantra pocket drumming (synced to `60 BPM` default master tempo), Holger Czukay ostinato bass, and Irmin Schmidt ring-modulated Farfisa stabs.
    - `:autobahn` (`:ab`): 1974 Kraftwerk *Autobahn* Minimoog resonant octave-chug bass, Doppler highway car pass-by whooshes, and soaring flute/synth lead melody.
    - `:neu` (`:hal`, `:hallogallo`, `:motorik`, `:kraut`): 1972 Neu! *Hallogallo* Klaus Dinger 4/4 Apache motorik beat, pedal bass, and Michael Rother phase-shifted octave-gliding guitar drones.
  - **Steve Albini / Big Black / Shellac Guitar Synthesizer** (`startContinuousAlbiniEngine` / `playAlbiniGuitar`, aliases `:albini`, `:steve_albini`, `:bigblack`, `:shellac`, `:kerosene`, `:ker`, `:passing`, `:pass`, `:passing_complexion`, `:badpenny`, `:bad_penny`):
    - Recreates Steve Albini's signature guitar sound across Big Black and Shellac (1984–2007) spanning 100 variation seeds with aluminum-neck guitar transients, copper-pick noise scrapes, Intersound IVP preamp peaking EQ distortion, and mechanical/dry acoustic percussion:
      - **Seeds 1–25: Big Black — "Kerosene" (1986, *Atomizer*)**: Travis Bean / Veleno solid aluminum-neck drone, copper plectrum attack, searing minor-second and tritone riff dyads (E minor, F, Bb, B), cold mechanical Roland TR-606 drum machine.
      - **Seeds 26–50: Big Black — "Passing Complexion" (1986, *Atomizer*)**: Razor-sharp high treble edge, high-Q bandpass metal pick scrapes, buzzsaw Intersound IVP overdrive, jagged syncopated stabs, and sudden gated silences.
      - **Seeds 51–75: Big Black — "Bad Penny" / "Cables" / "Racer-X" (1984–1987)**: Menacing industrial noise-rock power riffs, low D / Drop D aluminum clank, heavy grinding industrial groove.
      - **Seeds 76–100: Shellac — "Prayer to God" / "At Action Park" (1994–2007)**: Minimalist math-rock / noise-rock dynamic tension, Travis Bean TB1000S direct into Intersound IVP preamp, extreme dynamic range (whisper to concussive blast), Todd Trainer dry uncompressed room drums.
  - `:reacto` (`startTrackContinuousSoundEngine`): Multi-oscillator continuous drone/arpeggiator engine.
- **Acoustic / Folk / Percussion / Foley**:
  - **Custom Isorhythm Engine (`iso-...`, `isorhythm-...`)**:
    - Synthesizes 14th-century Ars Nova polymetric isorhythms combining melodic pitch series (**Color**) and rhythmic duration series in 16th notes (**Talea**).
    - Syntax: `iso-<color>-<talea>[-<instrument>][-<tempo>][-<volumes>]` (instrument, quarter note tempo, and note volumes optional, whitespace-insensitive, tolerant of trailing hyphens).
    - Color notes: Melodic notes A–G (defaulting to octave 4), sharps `#`, flats `b`, rests `R` / `_` with optional sixteenth duration (e.g. `R4`, defaulting to 1 sixteenth note if omitted), and microtonal pitch adjustments `m<cents>` (minus/lower) and `p<cents>` (plus/higher) (e.g. `A#4m50` = 50 cents flat, `C3p25` = 25 cents sharp, `Am50` = A4 minus 50 cents) with exact frequency $f = f_0 \times 2^{\Delta c / 1200}$.
    - Talea durations: Single digits (0–9 sixteenth notes) or colon-separated non-negative integers (`4:0:2:8:7:24`), requiring at least one duration $> 0$. A duration of `0` in talea skips that member of the color.
    - Note volumes: Specified after tempo (or without tempo if colon-delimited or matching color/talea length), scaled into normalized per-step velocities ($0.0 \dots 1.0$) modulating note amplitude. When volumes have a separate length from color and talea, they **must be delimited by colons** (e.g. `iso-C4D4-22-120-80:50:100` or `iso-C4D4-1324-120-80:50:100` or decimals `0.8:0.5:1.0`). Single-digit volume sequences (e.g. `85`) are supported when their length equals the color or talea length.
    - Disambiguation: Instruments are alphabetic strings; tempos are numeric BPM values; volumes are colon-delimited numbers or digits following tempo.
    - Tripartite Polymetric Cycle: When volumes are provided, the full cycle length in notes is the least common multiple of all three lengths:
      $$\text{cycleNotes} = \text{LCM}(N_C, N_T, N_V) = \text{LCM}(\text{LCM}(N_C, N_T), N_V)$$
      When volumes are omitted, $\text{cycleNotes} = \text{LCM}(N_C, N_T)$. The total cycle duration in sixteenth notes is calculated as the exact sum of step durations over the full $\text{cycleNotes}$ steps:
      $$\text{cycle16ths} = \sum_{i=0}^{\text{cycleNotes}-1} \text{dur}_i$$
      where $\text{dur}_i = 0$ if $T_i = 0$, $N$ if $C_i = R\langle N \rangle$, 1 if $C_i = R$, else $T_i$ (indexed modulo the respective series lengths).
    - Supported Instruments: 10 medieval instruments (`organ`, `lute`, `recorder`, `vielle`, `crumhorn`, `shawm`, `sackbut`, `hurdygurdy`, `dulcimer`, `voice`) plus virtual instruments (`albini`, `fripp`, `mellotron`, `theremin`, `moog`, `ondes`, `chug`, `marimba`). Default: `organ`.
    - Strict Validation: Malformed commands return explicit syntax/range errors and are never added to the A/V track bank.
    - DAW Integration & Track Cloning: Created and cloned tracks seamlessly route through the 12 Track FX modules, pitch bend wheel, track faders, and Master Bus. Cloned isorhythm and special prompt tracks preserve `isIsorhythm`, `isorhythmConfig`, `isoDefaultTempo`, `promptSeed`, and `specialPromptSeed`, correctly instantiating continuous sound synthesis engines upon unmuting and responding dynamically to pitch (cents) sliders. The Track FX Inspector modal displays an Isorhythm Architecture banner with complete Color, Talea, Cycle, Instrument, and Note Volumes details.
    - REPL Input History: Up/Down arrow navigation traverses command history with automatic caret positioning at the end of input, persists across browser sessions in `localStorage`, and is preserved through expression cache purges.
  - **Audio Recording Settings Default & Muted Track Zero-Leakage Standard**:
    - **Save Settings Checkbox**: The Record Audio modal includes a default-checked checkbox (`recordSaveSettingsCheck`) that automatically saves project settings (`.json`) alongside the recorded WAV file upon stopping audio capture.
    - **Zero-Leakage & Dual-Gating Standard**: Muted tracks are guaranteed to emit zero sound. All audio input is dual-gated at both `inputNode` (`gain = 0.0`) and `gainNode` (`gain = 0.0`), auto-volume LFO gain (`autoVolLFOGain`) is forced to 0.0, and continuous sound engines are stopped. Master volume adjustments, Master Sync, pitch-tempo coupling, and adding new tracks in build half mode are strictly prevented from unmuting or leaking sound through muted tracks.
  - `:flute` (`playSynthesizedFlute`), `:whistle` (`playHumanWhistleLayer`), `:medieval` (`playMedievalInstrumentNote`), `:isorhythm` (`playIsorhythmDemo`).
  - `:brushes` (`playJazzBrushStirs`), `:kickdrum` (`playDrummerKickDrum`).
  - `:seagulls` (`playSeagullCalls`), `:duck` (`playDuckQuackVocalizations`), `:splash` (`playWaterSplashAcoustic`), `:fireworks` (`playSynthesizedFireworks`), `:crying` (`playHumanCryingLayer`).

---

## 8. Server Startup & Troubleshooting Guide

### 8.1 Starting the Server
From `/Users/fred/dev/haskell/Lutu`:
```bash
# Run the compiled binary directly on http://localhost:3000/
./lutu-web

# Or rebuild and run via Cabal if Haskell source files changed:
cabal build exe:lutu-web && ./lutu-web
```

### 8.2 Troubleshooting Common Issues
1. **Port 3000 Already in Use (`resource busy`)**:
   ```bash
   lsof -i :3000
   pkill -f lutu-web
   ./lutu-web
   ```
2. **Browser Audio Suspended or Unresponsive**:
   - Click anywhere on the page or toggle **Sound: ON** to resume the browser's `AudioContext`.
   - Type `:purge` to clear all tracks and reset the audio graph, or `:reset` to zero all Master and Track FX modules.

### 8.3 Post-Testing Audio Cleanup
Always ensure no background test processes or headless browser instances are left running:
```bash
# Terminate any lingering headless Chrome instances used for audio testing
pkill -f "Google Chrome.*--headless"

# Terminate any lingering test runners
pkill -f "test_all_prompts_stress.js"
pkill -f "test_10_tracks_long_term.js"
```
