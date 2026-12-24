module

public import DCH.Unified.Barrier
public import DCH.FingerTree.SearchExecution
public import DCH.FingerTree.HeapBuild
public import DCH.FingerTree.MeasuredSplit
public import DCH.Machine.ArenaSweep
import Mathlib.Tactic

/-! A ten-field record layout and the proved (2,4)-tree operation layer used
by the unified merger. The field assignments deliberately preserve the nine
fields used by `SearchMachine`: fields 0–6 are links, 7–8 are search keys,
and field 9 is the opaque caller payload. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24

open PointerMachine HeapFrame FingerTree
open scoped Classical

abbrev Fields := Fin 10
abbrev Record := Fields → Word
abbrev Rows := HeapFrame.Rows 10

def prevField : Fields := 0
def nextField : Fields := 1
def parentField : Fields := 2
def child0Field : Fields := 3
def child1Field : Fields := 4
def child2Field : Fields := 5
def child3Field : Fields := 6
def lowField : Fields := 7
def highField : Fields := 8
def payloadField : Fields := 9

def ptrAt (r : Record) (f : Fields) : Option ℕ :=
  match r f with | .ptr a => some a | _ => none

/-- A balanced logical shape whose rows are stored by `addr`.  Leaves are
listed in chain order; every level is listed from left to right. -/
structure Shape (α : Type*) where
  height : ℕ
  levels : List (List α)
  level_count : levels.length = height + 1
  leaves : List α
  leaf_level : levels.head? = some leaves
  leaf_nodup : leaves.Nodup
  degree : α → ℕ
  /-- Every non-root internal node has between two and four children. -/
  arities : ∀ level ∈ levels.drop 1, ∀ node ∈ level,
    2 ≤ degree node ∧ degree node ≤ 4

def Shape.potential {α : Type*} (s : Shape α) : ℕ :=
  ((s.levels.drop 1).flatten.map (fun node => FingerTree.degreeCredit (s.degree node))).sum

def levelLinks (owned : Rows) (level : List ℕ) : Prop :=
  ∀ i a, level[i]? = some a → ∃ row, owned.lookup a = some row ∧
    ptrAt row prevField = (level[i-1]?) ∧
    ptrAt row nextField = (level[i+1]?)

def leafPayloads (owned : Rows) : List ℕ → List Word → Prop
  | [], [] => True
  | a :: as, x :: xs => ∃ row, owned.lookup a = some row ∧
      row payloadField = x ∧ leafPayloads owned as xs
  | _, _ => False

/-- Pointers in owned records may point to another owned record. Leaf payload
field 9 is opaque and may contain a caller pointer. -/
def closed_ptrs (owned : Rows) : Prop :=
  ∀ i row, owned.lookup i = some row → ∀ f : Fields, f ≠ payloadField →
    ∀ a, row f = .ptr a → a ∈ owned.keys

/-- Physical tree representation at record width ten. `leafPayloads` fixes
the externally visible order, while `levels` and `levelLinks` record the
leaf and internal horizontal links. -/
def Rep (root leftEnd rightEnd : ℕ) (xs : List Word) (phi : ℕ)
    (owned : Rows) : Prop :=
  ∃ shape : Shape ℕ,
    shape.leaves.head? = some leftEnd ∧ shape.leaves.getLast? = some rightEnd ∧
    (shape.levels.getLast?).join = some [root] ∧
    leafPayloads owned shape.leaves xs ∧
    (∀ level ∈ shape.levels, levelLinks owned level) ∧
    closed_ptrs owned ∧
    phi = shape.potential

/-- The physical record schema leaves the payload word opaque. -/
theorem payload_is_not_a_link (r : Record) (w : Word) :
    Function.update r payloadField w payloadField = w := by
  simp

/-- The already verified amortized logical operations used to derive local
balance work bounds for a physical implementation. -/
abbrev LogicalTree := FingerTree.Tree
abbrev LogicalCursor := FingerTree.Cursor

def insertRight := @FingerTree.insertRight
def delete := @FingerTree.delete
def fingerSplit := @FingerTree.fingerSplit
def join := @FingerTree.join

/-- The fixed-width machine layout for client implementations. This type
alias makes width ten part of the exported API rather than a parameter. -/
abbrev Program (regs : ℕ) := Routine regs 10

/-- The read-only search controller from `SearchMachine`, exposed as a
finite `Routine`.  Its nine machine fields are exactly the first nine fields
of the ten-field physical rows; field 9 is carried through as an opaque
caller field. -/
abbrev searchCore : Routine 10 9 where
  labels := DCH.FingerTree.SearchMachine.machine.labels
  first := DCH.FingerTree.ReadCode.entry DCH.FingerTree.SearchMachine.blocks 0
  code := DCH.FingerTree.SearchMachine.machine.code

/-- One search operation over ten-field records.  `stepSearch` is kept as a
separate exported name for clients that compose the controller. -/
def stepSearch : Program 10 := RecordFields.routine searchCore 1

def fingerSearch : Program 10 := stepSearch

/-- The verified bulk-loader controller, made into a routine entry point at
its input stage. The tenth row field is preserved as the caller payload. -/
abbrev buildCore : Routine 10 9 where
  labels := (FingerTree.Code.Flow.machine FingerTree.Code.HeapBuild.blocks).labels
  first := FingerTree.Code.Flow.entry FingerTree.Code.HeapBuild.blocks 20
  code := (FingerTree.Code.Flow.machine FingerTree.Code.HeapBuild.blocks).code

/-- Executable ten-field bulk creation routine. -/
def create : Program 10 := RecordFields.routine buildCore 1

def reclaimRoot : Fin 10 := Arena.port (⟨1, by decide⟩ : Fin 6)
def reclaimHead : Fin 10 := Arena.head 6
def reclaimNext : Fin 10 := Arena.next 6
def reclaimNull : Fin 10 := Arena.null 6
def reclaimParent : Fin 10 := Arena.port (⟨0, by decide⟩ : Fin 6)
def reclaimGuard : Fin 10 := Arena.port (⟨5, by decide⟩ : Fin 6)

def readParent : Routine 10 10 :=
  ⟨2, 0, fun i => if i = 0 then .read reclaimHead parentField reclaimParent 1 else .halt⟩

def fixRootParent : Routine 10 10 :=
  Routine.branch (.equal reclaimHead reclaimRoot)
    (Assignment.routine (.clear reclaimParent) 10) (Routine.skip 10 10)

def installParent : Routine 10 10 :=
  Routine.seq reclaimGuard (Assignment.routine (.copy reclaimParent reclaimHead) 10)
    (Routine.branch (.equal reclaimHead reclaimNull)
      (Assignment.routine (.constant 1 reclaimGuard) 10)
      (Assignment.routine (.clear reclaimGuard) 10))

def reclaimLevel : Routine 10 10 :=
  Routine.seq reclaimGuard readParent <|
  Routine.seq reclaimGuard fixRootParent <|
  Routine.seq reclaimGuard (Arena.sweepFrom 6 8 nextField) installParent

/-- Executable bulk reclamation. Each horizontal level is released with the
hardware `.release` loop in `Arena.sweepFrom`; the parent of its first node
is saved before the sweep, so the next level can be reclaimed after the
current one is gone. -/
def reclaim : Program 10 :=
  Routine.seq reclaimGuard (Assignment.routine (.clear reclaimNull) 10) <|
  Routine.seq reclaimGuard (Assignment.routine (.clear reclaimGuard) 10)
    (Routine.repeatWhile (.equal reclaimGuard reclaimNull) reclaimGuard reclaimLevel)

private theorem foldl_max_peak {M : PointerMachine} (xs : List M.State) (n : ℕ) :
    xs.foldl (fun a s => max a s.heap.keys.card) n =
      max n (xs.foldl (fun a s => max a s.heap.keys.card) 0) := by
  induction xs generalizing n with
  | nil => simp
  | cons s xs ih =>
      simp only [List.foldl_cons, zero_max]
      rw [ih (max n s.heap.keys.card), ih s.heap.keys.card, max_assoc]

/-- Turn a concrete machine call into the trace consumed by `Routine.Runs`.
This records the same state list used by `PointerMachine.Call.space`. -/
private theorem call_trace {M : PointerMachine} {s t : M.State} (c : M.Call s t) :
    DCH.FingerTree.Code.Flow.Trace M s t c.time c.space := by
  suffices ∀ {i j : M.State} {ops states}, M.transitions.Execution i ops j states →
      DCH.FingerTree.Code.Flow.Trace M i j ops.length
        (states.foldl (fun a s => max a s.heap.keys.card) 0) from by
    simpa [PointerMachine.Call.time, PointerMachine.Call.space] using this c.exec
  intro i j ops states e
  induction e with
  | refl a => simpa using DCH.FingerTree.Code.Flow.Trace.refl a
  | @stepL a b z _ ops states tr _ ih =>
      simp only [List.length_cons, List.foldl_cons, zero_max]
      rw [foldl_max_peak states a.heap.keys.card]
      exact DCH.FingerTree.Code.Flow.Trace.step tr.2 ih

/-- A search call is also a `Routine.Runs` witness at the same clock and
peak. -/
private theorem routine_of_call {P : Routine R F} {s t : Store R F} {last : Fin P.labels}
    (c : P.machine.Call (P.state P.first s) (P.state last t)) :
    P.Runs s t c.time c.space := by
  exact ⟨last, c.halted, call_trace c⟩

private theorem widened_call_runs (P : Routine R F) (K : ℕ)
    (e : RecordFields.Extra K) {s t : Store R F} {last : Fin P.labels}
    (c : P.machine.Call (P.state P.first s) (P.state last t)) :
    (RecordFields.routine P K).Runs (RecordFields.store e s)
      (RecordFields.store (RecordFields.finish e c.states) t)
      (RecordFields.call e c).time (RecordFields.call e c).space := by
  exact routine_of_call (P := RecordFields.routine P K)
    (s := RecordFields.store e s)
    (t := RecordFields.store (RecordFields.finish e c.states) t) (last := last)
    (RecordFields.call e c)

/-- The ten-field routine executes the proved linear bulk loader. The
resulting nine-field projection retains the loader's root certificate; the
extra field follows the exact record-field execution history. -/
theorem create_runs (e : RecordFields.Extra 1)
    (m : FingerTree.Code.Memory) (xs : List FingerTree.Code.Leaves.Input)
    (uniq : (xs.map Prod.fst).Nodup)
    (input : FingerTree.Code.Leaves.chain m.heap xs)
    (ptr : m.regs 0 = FingerTree.Code.Leaves.head xs) (nonempty : xs ≠ []) :
    ∃ (n : FingerTree.Code.Memory) (a : ℕ) (v : Fin 9 → Word),
      ∃ c : buildCore.machine.Call
        (buildCore.state buildCore.first ⟨m.regs, m.heap⟩)
        (buildCore.state (FingerTree.Code.Flow.entry FingerTree.Code.HeapBuild.blocks 15)
          ⟨n.regs, n.heap⟩),
      create.Runs (RecordFields.store e ⟨m.regs, m.heap⟩)
        (RecordFields.store (RecordFields.finish e c.states) ⟨n.regs, n.heap⟩)
        (RecordFields.call e c).time (RecordFields.call e c).space ∧
      c.time ≤ 47 * xs.length + 11 ∧
      c.space ≤ m.heap.keys.card + (xs.length - 1) ∧
      n.regs 7 = .ptr a ∧ n.heap.lookup a = some v ∧
      v 2 = .ptr a ∧ v 1 = .nil := by
  obtain ⟨n, c, time, space, out⟩ :=
    FingerTree.Code.HeapBuild.build xs m uniq input ptr
  have empty : xs.isEmpty = false := by
    cases h : xs with
    | nil => exact False.elim (nonempty h)
    | cons a as => rfl
  rw [empty] at out
  obtain ⟨a, v, root, row, parent, next⟩ := out
  let coreCall : buildCore.machine.Call
      (buildCore.state buildCore.first ⟨m.regs, m.heap⟩)
      (buildCore.state (FingerTree.Code.Flow.entry FingerTree.Code.HeapBuild.blocks 15)
        ⟨n.regs, n.heap⟩) := c
  have run := widened_call_runs (P := buildCore) 1 e coreCall
  change create.Runs (RecordFields.store e ⟨m.regs, m.heap⟩)
    (RecordFields.store (RecordFields.finish e coreCall.states) ⟨n.regs, n.heap⟩)
    (RecordFields.call e coreCall).time (RecordFields.call e coreCall).space at run
  have time' : coreCall.time ≤ 47 * xs.length + 11 := time
  have space' : coreCall.space ≤ m.heap.keys.card + (xs.length - 1) := space
  exact ⟨n, a, v, coreCall, run, time', space', root, row, parent, next⟩

private theorem foldl_max_le {M : PointerMachine} (xs : List M.State) (bound : ℕ)
    (h : ∀ z ∈ xs, z.heap.keys.card ≤ bound) :
    xs.foldl (fun a z => max a z.heap.keys.card) 0 ≤ bound := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
      simp only [List.foldl_cons, zero_max]
      rw [foldl_max_peak xs z.heap.keys.card]
      exact max_le (h z (by simp)) (ih (fun w hw => h w (by simp [hw])))

/-- The existing level-linked search controller, now callable as an ordinary
routine over the nine link/key fields. -/
theorem searchCore_runs {ι : Type*} {t : FingerTree.Links ι ℝ}
    {addr : ι → ℕ} {mem : FingerTree.SearchMachine.Mem}
    (heap : FingerTree.SearchMachine.Stored t addr mem)
    {L : FingerTree.Layout t} {key : ℝ} {x y : ℕ}
    (target : L.Key key y) {f : FingerTree.Links.Fingers ι}
    (aligned : FingerTree.Links.Aligned t L f x 0)
    (reg : Fin 10 → Word) (args : FingerTree.SearchMachine.Args reg key)
    (fingers : FingerTree.SearchMachine.FingersAt addr reg f) :
    ∃ leaf fin,
      searchCore.Runs ⟨reg, mem⟩ ⟨fin, mem⟩
        (68 * (FingerTree.Links.distance L.n x y).log2 + 136) mem.keys.card ∧
      L.start leaf = y ∧ L.height leaf = 0 ∧ fin 3 = .ptr (addr leaf) := by
  obtain ⟨leaf, fin, c, start, height, ptr, time, stableHeap⟩ :=
    FingerTree.SearchMachine.search_call heap target aligned reg args fingers
  have stateBound : ∀ z ∈ c.states, z.heap.keys.card ≤ mem.keys.card := by
    intro z hz
    rw [stableHeap z hz]
  have peak : c.space ≤ mem.keys.card := by
    exact foldl_max_le c.states mem.keys.card stateBound
  have core : searchCore.Runs ⟨reg, mem⟩ ⟨fin, mem⟩ c.time c.space :=
    routine_of_call (P := searchCore) (s := ⟨reg, mem⟩) (t := ⟨fin, mem⟩) c
  exact ⟨leaf, fin, core.mono time peak, start, height, ptr⟩

/-- The nine search fields of a ten-field owned heap.  The tenth field is
left opaque to search and is preserved by the record-field lift. -/
def Stored10 {ι : Type*} (t : FingerTree.Links ι ℝ) (addr : ι → ℕ)
    (owned : Rows) : Prop :=
  FingerTree.SearchMachine.Stored t addr (Barrier.projectN 1 owned)

/-- Framed, zero-allocation finger search on ten-field rows. It returns the
matching leaf in register 3, leaves every row of `owned ∪ frame` unchanged,
and retains the supplied closed-pointer invariant. -/
theorem fingerSearch_runs {ι : Type*} {t : FingerTree.Links ι ℝ}
    {addr : ι → ℕ} {owned frame : Rows} (s : Store 10 10)
    (heap_eq : s.heap = owned ∪ frame) (disjoint : owned.Disjoint frame)
    (closed : closed_ptrs owned) (addr_owned : ∀ u, addr u ∈ owned.keys)
    (stored : Stored10 t addr owned)
    {L : FingerTree.Layout t} {key : ℝ} {x y : ℕ}
    (target : L.Key key y) {f : FingerTree.Links.Fingers ι}
    (aligned : FingerTree.Links.Aligned t L f x 0)
    (args : FingerTree.SearchMachine.Args s.reg key)
    (fingers : FingerTree.SearchMachine.FingersAt addr s.reg f) :
    ∃ leaf fin,
      fingerSearch.Runs s ⟨fin, s.heap⟩
        (136 * (1 + Nat.log 2 (FingerTree.Links.distance L.n x y + 1))) s.size ∧
      L.start leaf = y ∧ L.height leaf = 0 ∧ fin 3 = .ptr (addr leaf) ∧
      s.heap = owned ∪ frame ∧ owned.Disjoint frame ∧ closed_ptrs owned := by
  let mem : FingerTree.SearchMachine.Mem := Barrier.projectN 1 s.heap
  have storedWhole : FingerTree.SearchMachine.Stored t addr mem := by
    intro u
    change (Barrier.projectN 1 s.heap).lookup (addr u) = _
    rw [heap_eq, Barrier.projectN_union]
    have key : addr u ∈ (Barrier.projectN 1 owned).keys := by
      rw [Barrier.projectN_keys]
      exact addr_owned u
    rw [Finmap.lookup_union_left key]
    exact stored u
  obtain ⟨leaf, fin, c, start, height, ptr, time, stableHeap⟩ :=
    FingerTree.SearchMachine.search_call storedWhole target aligned s.reg args fingers
  have stateBound : ∀ z ∈ c.states, z.heap.keys.card ≤ mem.keys.card := by
    intro z hz
    rw [stableHeap z hz]
  have peak : c.space ≤ mem.keys.card := foldl_max_le c.states mem.keys.card stateBound
  let extra : RecordFields.Extra 1 := Barrier.extraN 1 s.heap
  let lifted := RecordFields.call extra c
  have finishExtra : ∀ i ∈ mem.keys, RecordFields.finish extra c.states i = extra i := by
    intro i hi
    apply RecordFields.finish_live
    intro z hz
    rw [stableHeap z hz]
    exact hi
  have finalHeap : RecordFields.heap (RecordFields.finish extra c.states) mem = s.heap := by
    calc
      RecordFields.heap (RecordFields.finish extra c.states) mem = RecordFields.heap extra mem :=
        RecordFields.congr mem finishExtra
      _ = s.heap := by
        simpa [mem, extra] using Barrier.heap_projectN 1 s.heap
  let base : Store 10 9 := ⟨s.reg, mem⟩
  let final : Store 10 9 := ⟨fin, mem⟩
  have startStore : RecordFields.store extra base = s := by
    cases s
    simp [RecordFields.store, base, mem, extra, Barrier.heap_projectN]
  have finishStore : RecordFields.store (RecordFields.finish extra c.states) final = ⟨fin, s.heap⟩ := by
    simp [RecordFields.store, final, finalHeap]
  have run : fingerSearch.Runs s ⟨fin, s.heap⟩ lifted.time lifted.space := by
    have widened := widened_call_runs (P := searchCore) 1 extra
      (s := base) (t := final) c
    rw [startStore, finishStore] at widened
    change fingerSearch.Runs s ⟨fin, s.heap⟩
      (RecordFields.call extra c).time (RecordFields.call extra c).space
    exact widened
  have liftedTime : lifted.time = c.time := RecordFields.call_time extra c
  have liftedPeak : lifted.space = c.space := RecordFields.call_space extra c
  have memSize : mem.keys.card = s.size := by
    simp [mem, PointerMachine.Store.size]
  have logarithmic : c.time ≤ 136 * (1 + Nat.log 2
      (FingerTree.Links.distance L.n x y + 1)) := by
    have logMono := Nat.log_mono_right (b := 2)
      (Nat.le_succ (FingerTree.Links.distance L.n x y))
    change Nat.log 2 (FingerTree.Links.distance L.n x y) ≤
      Nat.log 2 (FingerTree.Links.distance L.n x y + 1) at logMono
    rw [Nat.log2_eq_log_two] at time
    change c.time ≤ 68 * Nat.log 2 (FingerTree.Links.distance L.n x y) + 136 at time
    omega
  have peakBound : lifted.space ≤ s.size := by
    calc
      lifted.space = c.space := liftedPeak
      _ ≤ mem.keys.card := peak
      _ = s.size := memSize
  have timeBound : lifted.time ≤ 136 * (1 + Nat.log 2
      (FingerTree.Links.distance L.n x y + 1)) := by
    calc
      lifted.time = c.time := liftedTime
      _ ≤ _ := logarithmic
  have runBound := run.mono timeBound peakBound
  exact ⟨leaf, fin, runBound, start, height, ptr, heap_eq, disjoint, closed⟩

/-- A frame-disjointness condition used by all framed executions. -/
def Framed (owned frame : Rows) : Prop := owned.Disjoint frame

theorem framed_ptr_closure {owned frame : Rows} (rep : closed_ptrs owned)
    (_disjoint : Framed owned frame) {i row f a}
    (lookup : owned.lookup i = some row) (notPayload : f ≠ payloadField)
    (ptr : row f = .ptr a) : a ∈ owned.keys :=
  rep i row lookup f notPayload a ptr

/-- Two consecutive levels in the bottom-up reclaim schedule. -/
def LevelsAdjacent (levels : List (List ℕ)) (L₁ L₂ : List ℕ) : Prop :=
  ∃ before after, levels = before ++ L₁ :: L₂ :: after

/-- A bottom-up schedule of horizontal arena spines, with each level's first
node pointing to the first node of its parent level. -/
def LevelsReclaimable (root : ℕ) (h : Rows) (levels : List (List ℕ)) : Prop :=
  levels.flatten.Nodup ∧
  (∀ L ∈ levels, L ≠ [] ∧ Arena.SpineAt nextField h L) ∧
  (∀ L₁ L₂, LevelsAdjacent levels L₁ L₂ →
    ∀ a₁ a₁s a₂ a₂s, L₁ = a₁ :: a₁s → L₂ = a₂ :: a₂s →
      ∃ row, h.lookup a₁ = some row ∧ row parentField = .ptr a₂ ∧ a₁ ≠ root) ∧
  ∃ last, levels.getLast? = some last ∧ ∃ a as, last = a :: as ∧ a = root

/-- Clearing rows disjoint from a spine leaves that spine readable. -/
theorem spineAt_clearedRows {field : Fin 10} {h : Rows} {xs ys : List ℕ}
    (spine : Arena.SpineAt field h ys)
    (disjoint : ∀ a, a ∈ xs → a ∉ ys) :
    Arena.SpineAt field (Arena.clearedRows h xs) ys := by
  induction xs generalizing h with
  | nil => simpa [Arena.clearedRows] using spine
  | cons a xs ih =>
    change Arena.SpineAt field (Arena.clearedRows (h.erase a) xs) ys
    apply ih
    · exact Arena.SpineAt.erase spine (disjoint a (by simp))
    · intro b hb
      exact disjoint b (by simp [hb])

theorem readParent_runs (s : Store 10 10) (a : ℕ) (row : Record)
    (hptr : s.reg reclaimHead = .ptr a) (hlk : s.heap.lookup a = some row) :
    readParent.Runs s ⟨Function.update s.reg reclaimParent (row parentField), s.heap⟩ 1 s.size := by
  refine ⟨(1 : Fin 2), rfl, ?_⟩
  have step : readParent.machine.step (readParent.state readParent.first s) =
      some (readParent.state (1 : Fin 2)
        ⟨Function.update s.reg reclaimParent (row parentField), s.heap⟩) := by
    simp [PointerMachine.step, Routine.state, readParent, hptr, hlk]
  exact (FingerTree.Code.Flow.Trace.step step (FingerTree.Code.Flow.Trace.refl _)).weaken
    le_rfl (by simp [Routine.state, Store.size])

theorem fixRootParent_runs (s : Store 10 10) :
    ∃ t, fixRootParent.Runs s t 2 s.size ∧ t.heap = s.heap ∧
      (s.reg reclaimHead = s.reg reclaimRoot →
        t.reg = Function.update s.reg reclaimParent .nil) ∧
      (s.reg reclaimHead ≠ s.reg reclaimRoot → t = s) := by
  by_cases h : s.reg reclaimHead = s.reg reclaimRoot
  · let u : Store 10 10 := ⟨Function.update s.reg reclaimParent .nil, s.heap⟩
    have aok : (Assignment.clear reclaimParent).eval s = some u := by
      simp [Assignment.eval, u, Store.put]
    have arun := Assignment.runs (F := 10) aok
    have br : (Comparison.equal reclaimHead reclaimRoot).target s = some true := by
      simp [Comparison.target, h]
    have run := Routine.branch_runs (P := (Assignment.clear reclaimParent).routine 10)
      (Q := Routine.skip 10 10) br arun
    refine ⟨u, run.mono (by omega) (by simp [Store.size]), rfl, ?_, ?_⟩
    · intro _; rfl
    · intro hn; exact (hn h).elim
  · let u : Store 10 10 := s
    have arun : (Routine.skip 10 10).Runs s u 0 s.size := by
      exact Routine.skip_runs _
    have br : (Comparison.equal reclaimHead reclaimRoot).target s = some false := by
      simp [Comparison.target, h]
    have run := Routine.branch_runs (P := (Assignment.clear reclaimParent).routine 10)
      (Q := Routine.skip 10 10) br arun
    refine ⟨u, run.mono (by omega) (by simp), rfl, ?_, ?_⟩
    · intro he
      exact (h he).elim
    · intro _; rfl

theorem installParent_runs (s : Store 10 10) :
    ∃ t, installParent.Runs s t 5 s.size ∧ t.heap = s.heap ∧
      t.reg reclaimHead = s.reg reclaimParent ∧
      t.reg reclaimRoot = s.reg reclaimRoot ∧ t.reg reclaimNull = s.reg reclaimNull ∧
      (s.reg reclaimParent = s.reg reclaimNull → t.reg reclaimGuard = .scalar 1) ∧
      (s.reg reclaimParent ≠ s.reg reclaimNull → t.reg reclaimGuard = .nil) := by
  let u : Store 10 10 := ⟨Function.update s.reg reclaimHead (s.reg reclaimParent), s.heap⟩
  have aok : (Assignment.copy reclaimParent reclaimHead).eval s = some u := by
    simp [Assignment.eval, u, Store.put]
  have arun := Assignment.runs (F := 10) aok
  have hhead : u.reg reclaimHead = s.reg reclaimParent := by simp [u]
  have hnull : u.reg reclaimNull = s.reg reclaimNull := by
    change Function.update s.reg reclaimHead (s.reg reclaimParent) reclaimNull = s.reg reclaimNull
    rw [Function.update_of_ne (by decide : reclaimNull ≠ reclaimHead)]
  have hroot : u.reg reclaimRoot = s.reg reclaimRoot := by
    change Function.update s.reg reclaimHead (s.reg reclaimParent) reclaimRoot = s.reg reclaimRoot
    rw [Function.update_of_ne (by decide : reclaimRoot ≠ reclaimHead)]
  by_cases h : s.reg reclaimParent = s.reg reclaimNull
  · let v : Store 10 10 := ⟨Function.update u.reg reclaimGuard (.scalar 1), u.heap⟩
    have aok' : (Assignment.constant 1 reclaimGuard).eval u = some v := by
      simp [Assignment.eval, v, Store.put]
    have br : (Comparison.equal reclaimHead reclaimNull).target u = some true := by
      simp [Comparison.target, hhead, hnull, h]
    have brun := Routine.branch_runs
      (P := (Assignment.constant 1 reclaimGuard).routine 10)
      (Q := (Assignment.clear reclaimGuard).routine 10)
      br (Assignment.runs (F := 10) aok')
    have run := Routine.seq_runs reclaimGuard arun brun
    have run' : installParent.Runs s v 5 s.size := by
      change (Routine.seq reclaimGuard ((Assignment.copy reclaimParent reclaimHead).routine 10)
        (Routine.branch (Comparison.equal reclaimHead reclaimNull)
          ((Assignment.constant 1 reclaimGuard).routine 10)
          ((Assignment.clear reclaimGuard).routine 10))).Runs
        s v 5 s.size
      exact run.mono (by omega) (by simp [u, Store.size])
    refine ⟨v, run', by rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [v, u, Function.update_of_ne (by decide : reclaimHead ≠ reclaimGuard)]
    · have hv : v.reg reclaimRoot = u.reg reclaimRoot := by
        change Function.update u.reg reclaimGuard (.scalar 1) reclaimRoot = u.reg reclaimRoot
        rw [Function.update_of_ne (by decide : reclaimRoot ≠ reclaimGuard)]
      exact hv.trans hroot
    · have hv : v.reg reclaimNull = u.reg reclaimNull := by
        change Function.update u.reg reclaimGuard (.scalar 1) reclaimNull = u.reg reclaimNull
        rw [Function.update_of_ne (by decide : reclaimNull ≠ reclaimGuard)]
      exact hv.trans hnull
    · intro _; simp [v]
    · intro hn; exact (hn h).elim

  · let v : Store 10 10 := ⟨Function.update u.reg reclaimGuard .nil, u.heap⟩
    have aok' : (Assignment.clear reclaimGuard).eval u = some v := by
      simp [Assignment.eval, v, Store.put]
    have br : (Comparison.equal reclaimHead reclaimNull).target u = some false := by
      simp [Comparison.target, hhead, hnull, h]
    have brun := Routine.branch_runs
      (P := (Assignment.constant 1 reclaimGuard).routine 10)
      (Q := (Assignment.clear reclaimGuard).routine 10)
      br (Assignment.runs (F := 10) aok')
    have run := Routine.seq_runs reclaimGuard arun brun
    have run' : installParent.Runs s v 5 s.size := by
      change (Routine.seq reclaimGuard ((Assignment.copy reclaimParent reclaimHead).routine 10)
        (Routine.branch (Comparison.equal reclaimHead reclaimNull)
          ((Assignment.constant 1 reclaimGuard).routine 10)
          ((Assignment.clear reclaimGuard).routine 10))).Runs s v 5 s.size
      exact run.mono (by omega) (by simp [u, Store.size])
    refine ⟨v, run', by rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [v, u, Function.update_of_ne (by decide : reclaimHead ≠ reclaimGuard)]
    · have hv : v.reg reclaimRoot = u.reg reclaimRoot := by
        change Function.update u.reg reclaimGuard .nil reclaimRoot = u.reg reclaimRoot
        rw [Function.update_of_ne (by decide : reclaimRoot ≠ reclaimGuard)]
      exact hv.trans hroot
    · have hv : v.reg reclaimNull = u.reg reclaimNull := by
        change Function.update u.reg reclaimGuard .nil reclaimNull = u.reg reclaimNull
        rw [Function.update_of_ne (by decide : reclaimNull ≠ reclaimGuard)]
      exact hv.trans hnull
    · intro he; exact (h he).elim
    · intro _; simp [v]

theorem reclaimLevel_runs {a root nextA : ℕ} {as : List ℕ} (s : Store 10 10)
    (row : Record) (hnd : (a :: as).Nodup)
    (hspine : Arena.SpineAt nextField s.heap (a :: as))
    (hhead : s.reg reclaimHead = .ptr a)
    (hlookup : s.heap.lookup a = some row)
    (hroot : s.reg reclaimRoot = .ptr root)
    (hnull : s.reg reclaimNull = .nil) :
    ∃ t, reclaimLevel.Runs s t (4 * (a :: as).length + 14) s.size ∧
      t.heap = Arena.clearedRows s.heap (a :: as) ∧
      t.reg reclaimRoot = .ptr root ∧ t.reg reclaimNull = .nil ∧
      (a = root → t.reg reclaimHead = .nil ∧ t.reg reclaimGuard = .scalar 1) ∧
      (a ≠ root → row parentField = .ptr nextA →
        t.reg reclaimHead = .ptr nextA ∧ t.reg reclaimGuard = .nil) := by
  let s1 : Store 10 10 := ⟨Function.update s.reg reclaimParent (row parentField), s.heap⟩
  have r1 : readParent.Runs s s1 1 s.size := by
    simpa [s1] using readParent_runs s a row hhead hlookup
  have s1head : s1.reg reclaimHead = .ptr a := by
    change Function.update s.reg reclaimParent (row parentField) reclaimHead = .ptr a
    rw [Function.update_of_ne (by decide : reclaimHead ≠ reclaimParent)]
    exact hhead
  have s1root : s1.reg reclaimRoot = .ptr root := by
    change Function.update s.reg reclaimParent (row parentField) reclaimRoot = .ptr root
    rw [Function.update_of_ne (by decide : reclaimRoot ≠ reclaimParent)]
    exact hroot
  have s1null : s1.reg reclaimNull = .nil := by
    change Function.update s.reg reclaimParent (row parentField) reclaimNull = .nil
    rw [Function.update_of_ne (by decide : reclaimNull ≠ reclaimParent)]
    exact hnull
  by_cases har : a = root
  · have heq : s1.reg reclaimHead = s1.reg reclaimRoot := by
      rw [s1head, s1root, har]
    obtain ⟨s2, r2, h2heap, h2clear, h2same⟩ :=
      fixRootParent_runs s1
    have s2parent : s2.reg reclaimParent = .nil := by
      have := h2clear heq
      simpa [s1] using congrFun this reclaimParent
    have s2root : s2.reg reclaimRoot = .ptr root := by
      rw [h2clear heq]
      rw [Function.update_of_ne (by decide : reclaimRoot ≠ reclaimParent)]
      exact s1root
    have s2head : s2.reg reclaimHead = .ptr a := by
      rw [h2clear heq]
      rw [Function.update_of_ne (by decide : reclaimHead ≠ reclaimParent)]
      exact s1head
    have s2null : s2.reg reclaimNull = .nil := by
      rw [h2clear heq]
      rw [Function.update_of_ne (by decide : reclaimNull ≠ reclaimParent)]
      exact s1null
    have hspine2 : Arena.SpineAt nextField s2.heap (a :: as) := by
      rw [h2heap]
      simpa [s1] using hspine
    obtain ⟨s3, r3, h3heap, h3head, h3null, h3ports⟩ :=
      Arena.sweepFrom_runs nextField s2 (a :: as) hnd hspine2 s2head s2null
    have s3root : s3.reg reclaimRoot = .ptr root := by
      have hp := h3ports (⟨1, by decide⟩ : Fin 6)
      change s3.reg reclaimRoot = s2.reg reclaimRoot at hp
      exact hp.trans s2root
    have s3null : s3.reg reclaimNull = .nil := by
      exact h3null
    have s3parent : s3.reg reclaimParent = .nil := by
      have hp := h3ports (⟨0, by decide⟩ : Fin 6)
      change s3.reg reclaimParent = s2.reg reclaimParent at hp
      exact hp.trans s2parent
    obtain ⟨t, r4, h4heap, h4head, h4root, h4null, h4guard, h4neq⟩ := installParent_runs s3
    have hinstall : s3.reg reclaimParent = s3.reg reclaimNull := by
      rw [s3parent, s3null]
    have hs1 : s1.size = s.size := by simp [s1, Store.size]
    have ho2 := r2.output_size
    have ho3 := r3.output_size
    have hs2 : s2.size ≤ s.size := by omega
    have hs3 : s3.size ≤ s.size := by omega
    have r4' : installParent.Runs s3 t 5 s.size := r4.mono (by omega) hs3
    have all : reclaimLevel.Runs s t (4 * (a :: as).length + 14) s.size := by
      have q3 := Routine.seq_runs reclaimGuard r3 r4'
      have q2 := Routine.seq_runs reclaimGuard r2 q3
      have q4 := Routine.seq_runs reclaimGuard r1 q2
      change (Routine.seq reclaimGuard readParent
        (Routine.seq reclaimGuard fixRootParent
          (Routine.seq reclaimGuard (Arena.sweepFrom 6 8 nextField) installParent))).Runs
        s t (4 * (a :: as).length + 14) s.size
      exact q4.mono (k' := 4 * (a :: as).length + 14) (p' := s.size)
        (by omega) (by simp only [max_le_iff]; omega)
    refine ⟨t, all, ?_, h4root.trans s3root, h4null.trans s3null, ?_, ?_⟩
    · calc
        t.heap = s3.heap := h4heap
        _ = Arena.clearedRows s2.heap (a :: as) := h3heap
        _ = Arena.clearedRows s.heap (a :: as) := by simp [h2heap, s1]
    · intro _; exact ⟨h4head.trans s3parent, h4guard hinstall⟩
    · intro hn _; exact (hn har).elim
  · obtain ⟨s2, r2, h2heap, h2same, h2neq⟩ := fixRootParent_runs s1
    have hne : s1.reg reclaimHead ≠ s1.reg reclaimRoot := by
      intro hh
      rw [s1head, s1root] at hh
      exact har (Word.ptr.inj hh)
    have s2eq : s2 = s1 := h2neq hne
    have hspine2 : Arena.SpineAt nextField s2.heap (a :: as) := by
      rw [s2eq]
      simpa [s1] using hspine
    obtain ⟨s3, r3, h3heap, h3head, h3null, h3ports⟩ :=
      Arena.sweepFrom_runs nextField s2 (a :: as) hnd hspine2
        (by rw [s2eq]; exact s1head) (by rw [s2eq]; exact s1null)
    have s3root : s3.reg reclaimRoot = .ptr root := by
      have hp := h3ports (⟨1, by decide⟩ : Fin 6)
      change s3.reg reclaimRoot = s2.reg reclaimRoot at hp
      rw [s2eq] at hp
      exact hp.trans s1root
    have s3null : s3.reg reclaimNull = .nil := by
      exact h3null
    have s3parent : s3.reg reclaimParent = row parentField := by
      have hp := h3ports (⟨0, by decide⟩ : Fin 6)
      change s3.reg reclaimParent = s2.reg reclaimParent at hp
      rw [s2eq] at hp
      exact hp.trans (by
        change Function.update s.reg reclaimParent (row parentField) reclaimParent = row parentField
        rw [Function.update_self])
    obtain ⟨t, r4, h4heap, h4head, h4root, h4null, h4guard, h4neq⟩ := installParent_runs s3
    have hs1 : s1.size = s.size := by simp [s1, Store.size]
    have ho2 := r2.output_size
    have ho3 := r3.output_size
    have hs2 : s2.size ≤ s.size := by omega
    have hs3 : s3.size ≤ s.size := by omega
    have r4' : installParent.Runs s3 t 5 s.size := r4.mono (by omega) hs3
    have all : reclaimLevel.Runs s t (4 * (a :: as).length + 14) s.size := by
      have q3 := Routine.seq_runs reclaimGuard r3 r4'
      have q2 := Routine.seq_runs reclaimGuard r2 q3
      have q4 := Routine.seq_runs reclaimGuard r1 q2
      change (Routine.seq reclaimGuard readParent
        (Routine.seq reclaimGuard fixRootParent
          (Routine.seq reclaimGuard (Arena.sweepFrom 6 8 nextField) installParent))).Runs
        s t (4 * (a :: as).length + 14) s.size
      exact q4.mono (k' := 4 * (a :: as).length + 14) (p' := s.size)
        (by omega) (by simp only [max_le_iff]; omega)
    refine ⟨t, all, ?_, h4root.trans s3root, h4null.trans s3null, ?_, ?_⟩
    · calc
        t.heap = s3.heap := h4heap
        _ = Arena.clearedRows s2.heap (a :: as) := h3heap
        _ = Arena.clearedRows s.heap (a :: as) := by simp [s2eq, s1]
    · intro h; exact (har h).elim
    · intro _ hpar
      have hguard : s3.reg reclaimParent ≠ s3.reg reclaimNull := by
        rw [s3parent, s3null, hpar]
        simp
      exact ⟨h4head.trans (by rw [s3parent, hpar]), h4neq hguard⟩

theorem clearedRows_append (h : Rows) (xs ys : List ℕ) :
    Arena.clearedRows (Arena.clearedRows h xs) ys =
      Arena.clearedRows h (xs ++ ys) := by
  simp [Arena.clearedRows, List.foldl_append]

private theorem clearedRows_lookup_of_not_mem (h : Rows) (xs : List ℕ) {a : ℕ}
    (ha : a ∉ xs) : (Arena.clearedRows h xs).lookup a = h.lookup a := by
  induction xs generalizing h with
  | nil => rfl
  | cons b xs ih =>
    change (Arena.clearedRows (h.erase b) xs).lookup a = h.lookup a
    rw [ih (h.erase b) (by intro hb; exact ha (by simp [hb]))]
    rw [Finmap.lookup_erase_ne]
    intro e
    exact ha (by simp [e])

private theorem levelsReclaimable_tail {root a₁ a₂ : ℕ} {a₁s a₂s : List ℕ}
    {rest : List (List ℕ)} {h : Rows}
    (hr : LevelsReclaimable root h ((a₁ :: a₁s) :: (a₂ :: a₂s) :: rest)) :
    LevelsReclaimable root (Arena.clearedRows h (a₁ :: a₁s)) ((a₂ :: a₂s) :: rest) := by
  rcases hr with ⟨hnd, hsp, hadj, last, hlast, al, als, hleq, haleq⟩
  have hndApp : ((a₁ :: a₁s) ++ ((a₂ :: a₂s) :: rest).flatten).Nodup := by
    simpa [List.flatten_cons] using hnd
  have hndTail : ((a₂ :: a₂s) :: rest).flatten.Nodup := (List.nodup_append.mp hndApp).2.1
  have hdisj : ∀ x, x ∈ (a₁ :: a₁s) → x ∉ ((a₂ :: a₂s) :: rest).flatten :=
    fun x hx hm => (List.nodup_append.mp hndApp).2.2 x hx x hm rfl
  refine ⟨hndTail, ?_, ?_, last, ?_, al, als, hleq, haleq⟩
  · intro L hL
    have hL' : L ∈ (a₁ :: a₁s) :: (a₂ :: a₂s) :: rest := List.mem_cons_of_mem _ hL
    refine ⟨(hsp L hL').1, spineAt_clearedRows (hsp L hL').2 ?_⟩
    intro x hx hmemL
    exact hdisj x hx (List.mem_flatten.mpr ⟨L, hL, hmemL⟩)
  · intro L₁ L₂ hAdjT b₁ b₁s b₂ b₂s h1 h2
    rcases hAdjT with ⟨pre, suf, hEq⟩
    have hAdjAll : LevelsAdjacent ((a₁ :: a₁s) :: (a₂ :: a₂s) :: rest) L₁ L₂ :=
      ⟨(a₁ :: a₁s) :: pre, suf, by simp [hEq]⟩
    obtain ⟨row, hlk, hpar, hne⟩ := hadj L₁ L₂ hAdjAll b₁ b₁s b₂ b₂s h1 h2
    have hb1InTail : b₁ ∈ ((a₂ :: a₂s) :: rest).flatten := by
      refine List.mem_flatten.mpr ⟨L₁, ?_, by simp [h1]⟩
      rw [hEq]; simp
    have hb1NotInL1 : b₁ ∉ (a₁ :: a₁s) := fun hm => hdisj b₁ hm hb1InTail
    exact ⟨row, (clearedRows_lookup_of_not_mem h (a₁ :: a₁s) hb1NotInL1).trans hlk, hpar, hne⟩
  · simpa [List.getLast?_cons_cons] using hlast

private theorem reclaimLoop_runs (root : ℕ) (levels : List (List ℕ)) :
    ∀ (firstLeaf : ℕ) (s : Store 10 10),
      LevelsReclaimable root s.heap levels →
      (∃ rest, levels.head? = some (firstLeaf :: rest)) →
      s.reg reclaimRoot = .ptr root →
      s.reg reclaimHead = .ptr firstLeaf →
      s.reg reclaimNull = .nil →
      s.reg reclaimGuard = .nil →
      ∃ t, (Routine.repeatWhile (.equal reclaimGuard reclaimNull) reclaimGuard reclaimLevel).Runs
          s t (4 * levels.flatten.length + 16 * levels.length + 1) s.size ∧
        t.heap = Arena.clearedRows s.heap levels.flatten := by
  induction levels with
  | nil =>
    intro _ _ _ ⟨_, h⟩ _ _ _ _
    simp at h
  | cons L rest ih =>
    intro firstLeaf s hlevels hhead hroot hptr hnull hguard
    obtain ⟨as, hheadEq⟩ := hhead
    have hL : L = firstLeaf :: as := by
      simpa using hheadEq
    subst hL
    have hgo : (Comparison.equal reclaimGuard reclaimNull).target s = some true := by
      simp [Comparison.target, hguard, hnull]
    rcases hlevels with ⟨hndAll, hspAll, hadjAll, last, hlast, al, als, hleq, haleq⟩
    have hndApp : ((firstLeaf :: as) ++ rest.flatten).Nodup := by
      simpa [List.flatten_cons] using hndAll
    have hndL : (firstLeaf :: as).Nodup := (List.nodup_append.mp hndApp).1
    have hspL : Arena.SpineAt nextField s.heap (firstLeaf :: as) :=
      (hspAll (firstLeaf :: as) List.mem_cons_self).2
    cases rest with
    | nil =>
      have hrootEq : firstLeaf = root := by
        have : last = firstLeaf :: as := by simpa using hlast.symm
        rw [this] at hleq
        cases hleq
        exact haleq
      obtain ⟨row, hlk, _⟩ := hspL.1
      obtain ⟨t, rLevel, hheapT, _, hnullT, hcaseRoot, _⟩ :=
        reclaimLevel_runs (nextA := 0) s row hndL hspL hptr hlk hroot hnull
      obtain ⟨_, hguardT⟩ := hcaseRoot hrootEq
      have hstop : (Comparison.equal reclaimGuard reclaimNull).target t = some false := by
        simp [Comparison.target, hguardT, hnullT]
      have rDone := Routine.while_done (test := .equal reclaimGuard reclaimNull)
        (reg := reclaimGuard) (body := reclaimLevel) hstop
      have rAll := Routine.while_step hgo rLevel rDone
      have htSize : t.size ≤ s.size := rLevel.output_size
      refine ⟨t, rAll.mono (by simp) (by simp only [max_le_iff]; omega), ?_⟩
      simpa [List.flatten_cons] using hheapT
    | cons L2 tail =>
      have hL2ne : L2 ≠ [] := (hspAll L2 (by simp)).1
      cases L2 with
      | nil => exact (hL2ne rfl).elim
      | cons nextLeaf nextAs =>
        have hAdj0 : LevelsAdjacent ((firstLeaf :: as) :: (nextLeaf :: nextAs) :: tail)
            (firstLeaf :: as) (nextLeaf :: nextAs) := ⟨[], tail, rfl⟩
        obtain ⟨row, hlk, hpar, hneRoot⟩ :=
          hadjAll (firstLeaf :: as) (nextLeaf :: nextAs) hAdj0 firstLeaf as nextLeaf nextAs rfl rfl
        obtain ⟨mid, rLevel, hheapMid, hrootMid, hnullMid, _, hcaseNext⟩ :=
          reclaimLevel_runs (nextA := nextLeaf) s row hndL hspL hptr hlk hroot hnull
        obtain ⟨hheadMid, hguardMid⟩ := hcaseNext hneRoot hpar
        have hlevelsNext : LevelsReclaimable root mid.heap ((nextLeaf :: nextAs) :: tail) := by
          rw [hheapMid]
          exact levelsReclaimable_tail ⟨hndAll, hspAll, hadjAll, last, hlast, al, als, hleq, haleq⟩
        obtain ⟨t, rRest, hheapT⟩ :=
          ih nextLeaf mid hlevelsNext ⟨nextAs, rfl⟩ hrootMid hheadMid hnullMid hguardMid
        have rAll := Routine.while_step hgo rLevel rRest
        have hmidSize : mid.size ≤ s.size := rLevel.output_size
        refine ⟨t, rAll.mono (by simp [List.flatten_cons, List.length_append]; omega)
          (by simp only [max_le_iff]; omega), ?_⟩
        rw [hheapT, hheapMid, clearedRows_append]
        rfl

theorem reclaim_runs (root firstLeaf : ℕ) (levels : List (List ℕ))
    (s : Store 10 10) (hlevels : LevelsReclaimable root s.heap levels)
    (hhead : ∃ rest, levels.head? = some (firstLeaf :: rest))
    (hroot : s.reg reclaimRoot = .ptr root)
    (hptr : s.reg reclaimHead = .ptr firstLeaf) :
    ∃ t, reclaim.Runs s t (4 * levels.flatten.length + 18 * levels.length + 8) s.size ∧
      t.heap = Arena.clearedRows s.heap levels.flatten ∧
      t.heap.keys = s.heap.keys \ levels.flatten.toFinset ∧
      (∀ a, a ∉ levels.flatten → t.heap.lookup a = s.heap.lookup a) := by
  let s1 : Store 10 10 := s.put reclaimNull .nil
  let s2 : Store 10 10 := s1.put reclaimGuard .nil
  have r1 : (Assignment.routine (.clear reclaimNull) 10).Runs s s1 1 s.size :=
    Assignment.runs (by simp [Assignment.eval, s1])
  have r2 : (Assignment.routine (.clear reclaimGuard) 10).Runs s1 s2 1 s1.size :=
    Assignment.runs (by simp [Assignment.eval, s2])
  have hs1Sz : s1.size = s.size := rfl
  have hs2Sz : s2.size = s.size := rfl
  have hroot2 : s2.reg reclaimRoot = .ptr root := by
    change Function.update (Function.update s.reg reclaimNull .nil) reclaimGuard .nil reclaimRoot = .ptr root
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    exact hroot
  have hptr2 : s2.reg reclaimHead = .ptr firstLeaf := by
    change Function.update (Function.update s.reg reclaimNull .nil) reclaimGuard .nil reclaimHead = .ptr firstLeaf
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    exact hptr
  have hnull2 : s2.reg reclaimNull = .nil := by
    change Function.update (Function.update s.reg reclaimNull .nil) reclaimGuard .nil reclaimNull = .nil
    rw [Function.update_of_ne (by decide), Function.update_self]
  have hguard2 : s2.reg reclaimGuard = .nil := by
    change Function.update (Function.update s.reg reclaimNull .nil) reclaimGuard .nil reclaimGuard = .nil
    rw [Function.update_self]
  obtain ⟨t, rLoop, hheapT⟩ :=
    reclaimLoop_runs root levels firstLeaf s2 hlevels hhead hroot2 hptr2 hnull2 hguard2
  have rAll := Routine.seq_runs reclaimGuard r1 (Routine.seq_runs reclaimGuard r2 rLoop)
  refine ⟨t, ?_, hheapT, ?_, ?_⟩
  · simpa [reclaim, hs1Sz, hs2Sz] using
      rAll.mono (k' := 4 * levels.flatten.length + 18 * levels.length + 8) (p' := s.size)
        (by omega) (by rw [hs1Sz, hs2Sz]; simp)
  · rw [hheapT, Arena.clearedRows_keys]
    rfl
  · intro a ha
    rw [hheapT]
    exact clearedRows_lookup_of_not_mem s.heap levels.flatten ha

theorem reclaim_framed_runs (root firstLeaf : ℕ) (levels : List (List ℕ))
    (s : Store 10 10) (owned frame : Rows) (hlevels : LevelsReclaimable root s.heap levels)
    (hhead : ∃ rest, levels.head? = some (firstLeaf :: rest))
    (hroot : s.reg reclaimRoot = .ptr root)
    (hptr : s.reg reclaimHead = .ptr firstLeaf)
    (hs : s.heap = owned ∪ frame) (hd : owned.Disjoint frame)
    (hok : owned.keys = levels.flatten.toFinset) :
    ∃ t, reclaim.Runs s t (4 * levels.flatten.length + 18 * levels.length + 8) s.size ∧
      t.heap = frame := by
  obtain ⟨t, hrun, hheap, hkeys, hlookup⟩ := reclaim_runs root firstLeaf levels s hlevels hhead hroot hptr
  refine ⟨t, hrun, ?_⟩
  apply Finmap.ext_lookup
  intro a
  by_cases ha : a ∈ levels.flatten
  · have hnotT : a ∉ t.heap.keys := by
      rw [hkeys]
      exact fun hm => (Finset.mem_sdiff.mp hm).2 (List.mem_toFinset.mpr ha)
    have hnotF : a ∉ frame.keys := by
      have hmemO : a ∈ owned := Finmap.mem_keys.mp (hok ▸ List.mem_toFinset.mpr ha)
      exact fun hmemF => hd a hmemO (Finmap.mem_keys.mp hmemF)
    rw [Finmap.lookup_eq_none.mpr (by simpa [Finmap.mem_keys] using hnotT),
      Finmap.lookup_eq_none.mpr (by simpa [Finmap.mem_keys] using hnotF)]
  · rw [hlookup a ha, hs]
    have hnotO : a ∉ owned := by
      intro hm
      have : a ∈ owned.keys := Finmap.mem_keys.mpr hm
      rw [hok, List.mem_toFinset] at this
      exact ha this
    exact Finmap.lookup_union_right hnotO

end DCH.Unified.Merger.FingerTree24
end
