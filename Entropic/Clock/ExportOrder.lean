import Init

/-! One register. Tick i draws b i and exports (old, b i) to fresh logical
slot i. The placement of ticks in integer layers is a separate map. -/
namespace Entropic.Clock.ExportOrder

variable {A : Type}

def record (seed : A) (b : Nat → A) : Nat → A × A
  | 0 => (seed, b 0)
  | i + 1 => (b i, b (i + 1))

def archive (seed : A) (b : Nat → A) (n i : Nat) : Option (A × A) :=
  if i < n then some (record seed b i) else none

theorem fresh (seed : A) (b : Nat → A) (n : Nat) :
    archive seed b n n = none ∧ archive seed b (n+1) n = some (record seed b n) := by
  simp [archive]

theorem retained (seed : A) (b : Nat → A) {i n m : Nat} (hi : i < n) (h : n ≤ m) :
    archive seed b m i = archive seed b n i := by
  simp [archive, hi, Nat.lt_of_lt_of_le hi h]

theorem depth_injective (seed : A) (b : Nat → A) {n m : Nat}
    (h : archive seed b n = archive seed b m) : n = m := by
  have a := congrFun h n
  have c := congrFun h m
  by_cases lt : n < m
  · simp [archive, lt] at a
  by_cases gt : m < n
  · simp [archive, gt] at c
  omega

theorem recover {seed : A} {b c : Nat → A} {i n : Nat} (hi : i < n)
    (h : archive seed b n = archive seed c n) : b i = c i := by
  have e := congrFun h i
  simp only [archive, ite_eq_left hi, Option.some.injEq] at e
  cases i <;> exact congrArg Prod.snd e

/-- Every earlier tick is at or below the layer of the later tick.
Ties allow any number of renewals within a layer. -/
def Ordered (τ : Nat → Int) : Prop := ∀ i j, i < j → τ i ≤ τ j

/-- Compare arbitrary fresh draws, holding the seed and route fixed.
Changing only draws above a cut cannot change the *outgoing old label*
at any tick at or below the cut. No access to a global archive is required. -/
def OldLocal (seed : A) (τ : Nat → Int) : Prop :=
  ∀ k (b c : Nat → A), (∀ i, τ i ≤ k → b i = c i) →
    ∀ j, τ j ≤ k → (record seed b j).1 = (record seed c j).1

def ArchiveLocal (seed : A) (τ : Nat → Int) : Prop :=
  ∀ k (b c : Nat → A), (∀ i, τ i ≤ k → b i = c i) →
    ∀ j, τ j ≤ k → archive seed b (j+1) = archive seed c (j+1)

variable {seed : A} {τ : Nat → Int}

theorem archiveLocal_of_ordered (h : Ordered τ) : ArchiveLocal seed τ := by
  intro k b c eq j hj
  have same (i : Nat) (hi : i ≤ j) : b i = c i := by
    by_cases e : i = j
    · subst i; exact eq j hj
    exact eq i (Int.le_trans (h i j (by omega)) hj)
  funext i
  unfold archive
  split
  · congr 1
    cases i with
    | zero => exact congrArg (Prod.mk seed) (same 0 (by omega))
    | succ t => simp only [record, same t (by omega), same (t+1) (by omega)]
  · rfl

theorem oldLocal_of_archiveLocal (h : ArchiveLocal seed τ) : OldLocal seed τ := by
  intro k b c eq j hj
  have e := congrFun (h k b c eq j hj) j
  simp only [archive, ite_eq_left (Nat.lt_succ_self j), Option.some.injEq] at e
  exact congrArg Prod.fst e

/-- A single independently variable draw detects a backward crossing. -/
theorem ordered_of_oldLocal {other : A} (ne : seed ≠ other) (h : OldLocal seed τ) :
    Ordered τ := by
  have step (i : Nat) : τ i ≤ τ (i+1) := by
    apply Classical.byContradiction
    intro back
    have e := h (τ (i+1)) (fun _ => seed) (fun n => if n = i then other else seed)
      (by intro n hn; exact (ite_eq_right (show n ≠ i from fun e => back (e ▸ hn))).symm)
      (i+1) (Int.le_refl _)
    simp [record, ne] at e
  intro i j hij
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j
    · subst i; exact step j
    exact Int.le_trans (ih (by omega)) (step j)

theorem locality_iff {other : A} (ne : seed ≠ other) :
    OldLocal seed τ ↔ Ordered τ :=
  ⟨ordered_of_oldLocal ne, fun h => oldLocal_of_archiveLocal (archiveLocal_of_ordered h)⟩

theorem archive_iff {other : A} (ne : seed ≠ other) :
    ArchiveLocal seed τ ↔ Ordered τ :=
  ⟨fun h => ordered_of_oldLocal ne (oldLocal_of_archiveLocal h), archiveLocal_of_ordered⟩

/-- For an active edge, endpoint ticks m and n may be many renewals apart.
The sign follows from old-label locality, placement and the unsigned step bounds. -/
theorem crossing {other : A} (ne : seed ≠ other) (h : OldLocal seed τ)
    {m n : Nat} {u v : Int} {E : Prop}
    (left : τ m = u) (right : τ n = v) (dir : E ↔ m < n)
    (active : v-u ≠ 0) (range : -1 ≤ v-u ∧ v-u ≤ 1) : E ↔ v-u = 1 := by
  have ord := ordered_of_oldLocal ne h
  rw [dir]
  constructor
  · intro lt
    have := ord m n lt
    omega
  intro pos
  by_cases eq : m = n
  · subst m; omega
  by_cases lt : m < n
  · exact lt
  have := ord n m (by omega)
  omega

/-- The active coordinate plane with the two spectator coordinates fixed at zero. -/
abbrev Site := Int × Int × Int × Int
def layer (x : Site) := x.1 - x.2.1
def straight (n : Nat) : Site := (n,0,0,0)
def zigzag (n : Nat) : Site := ((n+1)/2, n/2, 0, 0)

theorem zigzag_injective {i j : Nat} (eq : zigzag i = zigzag j) : i = j := by
  have h := congrArg (fun x : Site => x.1 + x.2.1) eq
  simp only [zigzag] at h
  omega

/-- Both moves use positive coordinate edges. -/
theorem adjacent (n : Nat) :
    let x := zigzag n
    zigzag (n+1) = (x.1+1, x.2.1, 0, 0) ∨ zigzag (n+1) = (x.1, x.2.1+1, 0, 0) := by
  simp only [zigzag, Prod.mk.injEq, and_true]
  omega

theorem returns (n : Nat) : layer (zigzag n) = (n : Int) % 2 := by
  simp only [layer, zigzag]
  omega

/-- The same trace can wait an arbitrary positive number of ticks per site. -/
def placed (route : Nat → Site) (stride : Nat) (n : Nat) : Int :=
  layer (route (n / stride))

theorem forward (stride : Nat) : Ordered (placed straight stride) := by
  intro i j lt
  simp only [placed, layer, straight, Int.sub_zero]
  exact Int.ofNat_le.mpr (Nat.div_le_div_right (Nat.le_of_lt lt))

theorem backward {stride : Nat} (pos : 0 < stride) :
    placed zigzag stride 0 = 0 ∧ placed zigzag stride stride = 1 ∧
    placed zigzag stride (2*stride) = 0 ∧ ¬ Ordered (placed zigzag stride) := by
  have a : placed zigzag stride 0 = 0 := by simp [placed, returns]
  have b : placed zigzag stride stride = 1 := by simp [placed, returns, Nat.div_self pos]
  have c : placed zigzag stride (2*stride) = 0 := by
    simp [placed, returns, Nat.mul_div_cancel _ pos]
  refine ⟨a,b,c,?_⟩
  intro ord
  have := ord stride (2*stride) (by omega)
  omega

/-- A perfect match across all fresh words identifies the next tick of this
register from its export pairs, without any geometric labels. -/
theorem copy_iff {other : A} (ne : seed ≠ other) (i j : Nat) :
    (∀ b : Nat → A, b i = (record seed b j).1) ↔ j = i+1 := by
  constructor
  · intro copies
    have e := copies (fun n => if n = i then other else seed)
    cases j with
    | zero => simp [record, Ne.symm ne] at e
    | succ m =>
      by_cases h : m = i
      · exact congrArg Nat.succ h
      simp [record, h, Ne.symm ne] at e
  · rintro rfl b
    rfl

/-- For each upper draw and lower old output there is at least one possible
word on which they differ. This is a support test, requiring no probabilities. -/
def Separated (seed : A) (τ : Nat → Int) : Prop :=
  ∀ i j, τ j < τ i → ∃ b : Nat → A, b i ≠ (record seed b j).1

theorem separated_iff {other : A} (ne : seed ≠ other) :
    Separated seed τ ↔ Ordered τ := by
  constructor
  · intro h
    apply ordered_of_oldLocal ne
    intro k b c eq j hj
    cases j with
    | zero => rfl
    | succ i =>
      apply eq i
      apply Classical.byContradiction
      intro bad
      obtain ⟨d, hd⟩ := h i (i+1) (by omega)
      exact hd rfl
  · intro h i j lt
    apply Classical.byContradiction
    intro no
    have same : ∀ b : Nat → A, b i = (record seed b j).1 := by
      intro b
      exact Classical.byContradiction fun e => no ⟨b,e⟩
    have next := (copy_iff ne i j).mp same
    have := h i j (by omega)
    omega

/-- Coverage is about the actual routes of the registers. Every active edge
is witnessed by two ticks of a common register, with E reporting tick order. -/
def Covers {X K R : Type} (signal E : X → K → Prop) (next : X → K → X)
    (route : R → Nat → X) : Prop :=
  ∀ x k, signal x k → ∃ r m n,
    route r m = x ∧ route r n = next x k ∧ (E x k ↔ m < n)

/-- The exact conclusion needed by Grid.Exports.agrees, with the two
unsigned hypotheses in the form supplied by Grid.read_step. -/
theorem agrees {X K R : Type} {signal E : X → K → Prop} {T : X → Int}
    {next : X → K → X} {route : R → Nat → X} {other : A} (ne : seed ≠ other)
    (read : ∀ x k, (signal x k ↔ T (next x k) - T x ≠ 0) ∧
      (-1 ≤ T (next x k) - T x ∧ T (next x k) - T x ≤ 1))
    (cover : Covers signal E next route)
    (sep : ∀ r, Separated seed (T ∘ route r)) :
    ∀ x k, signal x k → (E x k ↔ T (next x k) - T x = 1) := by
  intro x k s
  obtain ⟨r,m,n,l,h,e⟩ := cover x k s
  have loc := (locality_iff ne).mpr ((separated_iff ne).mp (sep r))
  exact crossing ne loc (congrArg T l) (congrArg T h) e
    ((read x k).1.mp s) (read x k).2

/-- Run any record-only update on marked events. The step sees the logical
slot and both labels. It can accumulate, for instance, a product of weights. -/
def replay {S : Type} (step : S → Nat → A × A → S) (init : S)
    (events : Nat → Site × (A × A)) : Nat → S
  | 0 => init
  | i+1 => step (replay step init events i) i (events i).2

def marked (seed : A) (b : Nat → A) (route : Nat → Site) (stride i : Nat) :=
  (route (i / stride), record seed b i)

theorem replay_eq {S : Type} (step : S → Nat → A × A → S) (init : S)
    (f g : Nat → Site × (A × A)) (same : ∀ i, (f i).2 = (g i).2) (n : Nat) :
    replay step init f n = replay step init g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [replay, replay, ih, same]

/-- Two placements of one rooted, strictly growing record chain. All
record-only updates agree on every prefix, including the same draw weights. -/
theorem counterexample (seed : A) (b : Nat → A) {stride : Nat} (pos : 0 < stride) :
    Ordered (placed straight stride) ∧ ¬ Ordered (placed zigzag stride) ∧
    (∀ n m, archive seed b n = archive seed b m → n = m) ∧
    ∀ (S : Type) (step : S → Nat → A × A → S) (init : S) (n : Nat),
      replay step init (marked seed b straight stride) n =
      replay step init (marked seed b zigzag stride) n := by
  exact ⟨forward stride, (backward pos).2.2.2, fun _ _ => depth_injective seed b,
    fun _ step init => replay_eq step init _ _ (fun _ => rfl)⟩

/-- The first two active axes. False selects +e₀ and true selects +e₁. -/
def move (x : Site) (k : Bool) : Site :=
  if k then (x.1,x.2.1+1,x.2.2) else (x.1+1,x.2)

def translate (x : Site) (n : Nat) : Site :=
  (x.1 + (zigzag n).1, x.2.1 + (zigzag n).2.1, x.2.2)

/-- Take one translated chain for every possible start. Every positive
active edge has a witness and the direction on each axis is constant. -/
theorem uniform_cover :
    Covers (fun _ _ => True) (fun _ _ => True) move translate := by
  intro x k _
  cases k with
  | false =>
    exact ⟨x,0,1,by simp [translate, zigzag],by simp [translate, zigzag, move], by simp⟩
  | true =>
    refine ⟨(x.1-1,x.2),1,2,?_,?_,by simp⟩ <;>
      simp [translate, zigzag, move] <;> omega

/-- Even allowing a different choice of clock cannot repair this routing
if the first edge crosses and the two-step diagonal is spatial. -/
theorem no_orientation (T : Site → Int) (x : Site)
    (active : T (move x false) ≠ T x)
    (diag : T (move (move x false) true) = T x) :
    ¬ Ordered (T ∘ translate x) := by
  intro ord
  have a := ord 0 1 (by decide)
  have b := ord 1 2 (by decide)
  have e₀ : translate x 0 = x := by simp [translate, zigzag]
  have e₁ : translate x 1 = move x false := by simp [translate, zigzag, move]
  have e₂ : translate x 2 = move (move x false) true := by simp [translate, zigzag, move]
  simp only [Function.comp_apply, e₀, e₁, e₂, diag] at a b
  exact active (Int.le_antisymm b a)

/-- No translated chain traverses either type of edge in reverse. -/
theorem coherent (r x : Site) (k : Bool) (m n : Nat)
    (l : translate r m = x) (h : translate r n = move x k) : m < n := by
  have sum (i : Nat) : (translate r i).1 + (translate r i).2.1 = r.1 + r.2.1 + i := by
    simp only [translate, zigzag]
    omega
  have a := sum m
  have b := sum n
  rw [l] at a
  rw [h] at b
  cases k <;> simp only [move, Bool.false_eq_true, ↓reduceIte] at b <;> omega

/-- Compress waits within each layer, keeping one tick per visit. On this
sequence the atlas gives unit jumps. The no-return test uses only equality
of the layers two crossings apart, without choosing a future direction. -/
def UnitJumps (t : Nat → Int) : Prop :=
  ∀ i, t (i+1) = t i + 1 ∨ t (i+1) = t i - 1

def NoTurn (t : Nat → Int) : Prop := ∀ i, t (i+2) ≠ t i

theorem rigid {t : Nat → Int} (jump : UnitJumps t) (nt : NoTurn t) :
    (∀ n : Nat, t n = t 0 + n) ∨ (∀ n : Nat, t n = t 0 - n) := by
  have constant (n : Nat) : t (n+1) - t n = t 1 - t 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have : t (n+1+1) ≠ t n := nt n
      have a := jump n
      have b := jump (n+1)
      omega
  have first : t 1 = t 0 + 1 ∨ t 1 = t 0 - 1 := jump 0
  rcases first with start | start
  · left
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := constant n; omega
  · right
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := constant n; omega

/-- A single oriented crossing plus the unoriented no-turn test suffices
on one register. The visit counter may pause for arbitrarily many ticks. -/
theorem ordered_visits {t : Nat → Int} (jump : UnitJumps t) (nt : NoTurn t)
    (start : t 0 < t 1) (visit : Nat → Nat)
    (serial : ∀ i j, i < j → visit i ≤ visit j) : Ordered (t ∘ visit) := by
  intro i j ij
  rcases rigid jump nt with up | down
  · simp only [Function.comp_apply]
    rw [up (visit i), up (visit j)]
    have := serial i j ij
    omega
  · have := down 1
    omega

/-- A stronger scheduling check. Use two register families, one starting
along each axis. Start them only on the plane of rank zero. -/
def rank (x : Site) : Int := x.1 + x.2.1

def offset (swap : Bool) (n : Nat) : Site :=
  let z := zigzag n
  if swap then (z.2.1,z.1,z.2.2) else z

def ray (swap : Bool) (r : Site) (n : Nat) : Site :=
  (r.1 + (offset swap n).1, r.2.1 + (offset swap n).2.1, r.2.2)

theorem ray_rank (swap : Bool) (r : Site) (n : Nat) :
    rank (ray swap r n) = rank r + n := by
  cases swap <;> simp [ray, offset, zigzag, rank] <;> omega

theorem ray_step (r s : Site) (n : Nat) :
    (ray false r (n+1) = move (ray false r n) false ∧
     ray true s (n+1) = move (ray true s n) true) ∨
    (ray false r (n+1) = move (ray false r n) true ∧
     ray true s (n+1) = move (ray true s n) false) := by
  simp [ray, offset, zigzag, move]
  omega

/-- Every site of nonnegative rank is visited exactly once by each family
over the entire history. Thus two register visits per site suffice to cover
both outgoing edges on the rooted half-space. -/
theorem one_visit (swap : Bool) (x : Site) (hx : 0 ≤ rank x) :
    ∃ r n, rank r = 0 ∧ ray swap r n = x ∧
      ∀ s m, rank s = 0 → ray swap s m = x → s = r ∧ m = n := by
  let n := (rank x).toNat
  let r : Site := (x.1 - (offset swap n).1, x.2.1 - (offset swap n).2.1, x.2.2)
  have here : ray swap r n = x := by simp [ray, r]
  have age : (n : Int) = rank x := by unfold n; omega
  have h := ray_rank swap r n
  rw [here] at h
  refine ⟨r,n,by omega,here,?_⟩
  intro s m root hit
  have a := ray_rank swap s m
  rw [hit] at a
  have eq : m = n := by omega
  subst m
  refine ⟨?_,rfl⟩
  have same := hit.trans here.symm
  simp [ray] at same
  exact Prod.ext same.1 (Prod.ext same.2.1 same.2.2)

/-- Coverage by consecutive renewals, with both roots and times fixed
by the two-family construction. -/
theorem rooted_cover (x : Site) (hx : 0 ≤ rank x) (k : Bool) :
    ∃ swap r n, rank r = 0 ∧ ray swap r n = x ∧ ray swap r (n+1) = move x k := by
  obtain ⟨r,n,a,b,_⟩ := one_visit false x hx
  obtain ⟨s,m,c,d,_⟩ := one_visit true x hx
  have u := ray_rank false r n
  have v := ray_rank true s m
  rw [b] at u
  rw [d] at v
  have eq : m = n := by omega
  subst m
  have sync := ray_step r s n
  rw [b,d] at sync
  rcases sync with f | g <;> cases k
  · exact ⟨false,r,n,a,b,f.1⟩
  · exact ⟨true,s,n,c,d,f.2⟩
  · exact ⟨true,s,n,c,d,g.2⟩
  · exact ⟨false,r,n,a,b,g.1⟩

end Entropic.Clock.ExportOrder
