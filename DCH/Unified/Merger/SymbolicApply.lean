module

public import DCH.Unified.Merger.SymbolicClip
import Mathlib.Tactic

/-! Symbolic descriptions for applying the three locally cached shortcut
owners to a replacement patch.  The geometric predicates here are the same
finite tagged predicates used by `PerturbCmp`; this file is the symbolic
interface used by the pointer-machine implementation. -/

@[expose] public section
noncomputable section

open DCH.PointerMachine
open DCH.Unified.Merger.PerturbCmp
open DCH.Merger
open DCH.Perturb (HasSign)
open scoped Classical

namespace DCH.Unified.Merger.SymbolicApply

/-- A symbolic shortcut is represented by its two tagged endpoints. -/
structure SymShortcut where
  a : TaggedPoint
  b : TaggedPoint
  deriving DecidableEq

/-- The three owner candidates consulted for one patch vertex. -/
structure MarkInput where
  point : TaggedPoint
  cand0 : Option SymShortcut
  cand1 : Option SymShortcut
  cand2 : Option SymShortcut
  deriving DecidableEq

/-- The exact symbolic orientation test used by the marking stage. -/
def strictlyAbove (v : TaggedPoint) (s : SymShortcut) : Bool :=
  decidePred polyOrient ![s.a, s.b, v] == Ordering.gt

/-- Return the first strictly supporting candidate in the prescribed order. -/
def markVertexSym (v : MarkInput) : Option SymShortcut :=
  (v.cand0.toList ++ v.cand1.toList ++ v.cand2.toList).find?
    (fun s => strictlyAbove v.point s)

/-- Mark a patch in list order, without changing any input vertex. -/
def markPatchSym (patch : List MarkInput) : List (Option SymShortcut) :=
  patch.map markVertexSym

theorem markPatchSym_length (patch : List MarkInput) :
    (markPatchSym patch).length = patch.length := by
  simp [markPatchSym]

/-- Retire the center handle exactly when no marked patch vertex selected it. -/
def retireCenterSym (patch : List MarkInput) (center : Option SymShortcut) :
    Option SymShortcut :=
  match center with
  | none => none
  | some s =>
      if (markPatchSym patch).any (fun owner => decide (owner = some s)) then none else some s

theorem retireCenterSym_none_iff (patch : List MarkInput) (s : SymShortcut) :
    retireCenterSym patch (some s) = none ↔
      (markPatchSym patch).any (fun owner => decide (owner = some s)) = true := by
  simp [retireCenterSym]

/-- A node in the symbolic clipped roof.  Edge crossings retain the original
edge endpoints and the shortcut whose line defines the crossing. -/
inductive SymRoofNode where
  | original (v : TaggedPoint)
  | projection (v : TaggedPoint) (s : SymShortcut)
  | crossing (v w : TaggedPoint) (s : SymShortcut)
  deriving DecidableEq

structure OwnedPoint where
  point : TaggedPoint
  owner : Option SymShortcut
  deriving DecidableEq

def physicalField (n : Fin 10) : Fin 10 := n

/-- Ten-field tagged-point row: coordinates and tag occupy fields 0--2,
followed by owner and patch-list successor in fields 3--4. -/
def physicalPointRow (p : TaggedPoint) (owner next : Word) : Fin 10 → Word :=
  fun f => if f.val = 0 then .scalar p.pt.1
    else if f.val = 1 then .scalar p.pt.2
    else if f.val = 2 then .scalar (p.tag.code : ℝ)
    else if f.val = 3 then owner
    else if f.val = 4 then next
    else .nil

/-- Ten-field doubly-linked shortcut row. -/
def physicalShortcutRow (a b : ℕ) (prev next : Word) : Fin 10 → Word :=
  fun f => if f.val = 0 then .ptr a
    else if f.val = 1 then .ptr b
    else if f.val = 5 then prev
    else if f.val = 6 then next
    else .nil

inductive RoofRecord where
  | original (v : ℕ)
  | projection (v s : ℕ)
  | crossing (v w s : ℕ)
  deriving DecidableEq

def RoofRecord.kind : RoofRecord → ℝ
  | .original _ => 0
  | .projection _ _ => 1
  | .crossing _ _ _ => 2

/-- Roof-node layout: kind/payload in fields 0--3, roof successor in field 4,
and the Arena ownership thread in field 9. -/
def physicalRoofRow (node : RoofRecord) (nextRoof nextOwned : Word) : Fin 10 → Word
  | f => if f.val = 0 then .scalar node.kind
    else if f.val = 1 then .ptr (match node with
      | .original v | .projection v _ | .crossing v _ _ => v)
    else if f.val = 2 then (match node with
      | .projection _ s | .crossing _ _ s => .ptr s
      | .original _ => .nil)
    else if f.val = 3 then (match node with
      | .crossing _ w _ => .ptr w
      | _ => .nil)
    else if f.val = 4 then nextRoof
    else if f.val = 9 then nextOwned
    else .nil

theorem physicalPointRow_x (p : TaggedPoint) (owner next : Word) :
    physicalPointRow p owner next (physicalField 0) = .scalar p.pt.1 := by
  simp [physicalPointRow, physicalField]

theorem physicalPointRow_y (p : TaggedPoint) (owner next : Word) :
    physicalPointRow p owner next (physicalField 1) = .scalar p.pt.2 := by
  simp [physicalPointRow, physicalField]

theorem physicalPointRow_tag (p : TaggedPoint) (owner next : Word) :
    physicalPointRow p owner next (physicalField 2) = .scalar (p.tag.code : ℝ) := by
  simp [physicalPointRow, physicalField]

theorem physicalPointRow_owner (p : TaggedPoint) (owner next : Word) :
    physicalPointRow p owner next (physicalField 3) = owner := by
  simp [physicalPointRow, physicalField]

theorem physicalPointRow_next (p : TaggedPoint) (owner next : Word) :
    physicalPointRow p owner next (physicalField 4) = next := by
  simp [physicalPointRow, physicalField]

theorem physicalShortcutRow_endpoints (a b : ℕ) (prev next : Word) :
    physicalShortcutRow a b prev next (physicalField 0) = .ptr a ∧
    physicalShortcutRow a b prev next (physicalField 1) = .ptr b := by
  simp [physicalShortcutRow, physicalField]

theorem physicalShortcutRow_links (a b : ℕ) (prev next : Word) :
    physicalShortcutRow a b prev next (physicalField 5) = prev ∧
    physicalShortcutRow a b prev next (physicalField 6) = next := by
  simp [physicalShortcutRow, physicalField]

theorem physicalRoofRow_threads (node : RoofRecord) (nextRoof nextOwned : Word) :
    physicalRoofRow node nextRoof nextOwned (physicalField 4) = nextRoof ∧
    physicalRoofRow node nextRoof nextOwned (physicalField 9) = nextOwned := by
  simp [physicalRoofRow, physicalField]

def endpointProjection (v : OwnedPoint) : List SymRoofNode :=
  match v.owner with
  | none => []
  | some s => [.projection v.point s]

def vertexNode (v : OwnedPoint) : List SymRoofNode :=
  match v.owner with
  | none => [.original v.point]
  | some _ => []

def edgeNodes (v w : OwnedPoint) : List SymRoofNode :=
  match v.owner, w.owner with
  | none, none => []
  | some s, none => [.crossing v.point w.point s]
  | none, some s => [.crossing v.point w.point s]
  | some s₁, some s₂ =>
      if s₁ = s₂ then [] else [.crossing v.point w.point s₁, .crossing v.point w.point s₂]

def clipEdgesSym : List OwnedPoint → List SymRoofNode
  | [] => []
  | [v] => vertexNode v
  | v :: (w :: rest) => vertexNode v ++ edgeNodes v w ++ clipEdgesSym (w :: rest)

/-- Produce a symbolic roof sequence in left-to-right order.  Endpoint
projections are inserted at the ends; crossings are inserted between their
source vertices. -/
def clipRoofSym (patch : List OwnedPoint) : List SymRoofNode :=
  match patch with
  | [] => []
  | first :: _ => endpointProjection first ++ clipEdgesSym patch ++
      (patch.getLast?).elim [] endpointProjection

theorem strictlyAbove_agrees (U : Finset Point) (v : TaggedPoint) (s : SymShortcut)
    (hv : v ∈ activePool U) (ha : s.a ∈ activePool U) (hb : s.b ∈ activePool U) :
    ∀ᶠ t in PerturbCmp.levels,
      HasSign (decidePred polyOrient ![s.a, s.b, v])
        (orientReal (s.a.eval t) (s.b.eval t) (v.eval t)) := by
  filter_upwards [PerturbCmp.suite_agrees U] with t hs
  exact hs.2.2.2.1 s.a ha s.b hb v hv

theorem symOrient_agrees (U : Finset Point) :
    ∀ᶠ t in PerturbCmp.levels,
      ∀ a ∈ activePool U, ∀ b ∈ activePool U, ∀ c ∈ activePool U,
        HasSign (decidePred polyOrient ![a, b, c])
          (orientReal (a.eval t) (b.eval t) (c.eval t)) := by
  filter_upwards [PerturbCmp.suite_agrees U] with t hs
  exact hs.2.2.2.1

/-! ### Pointer-machine orientation helper -/

theorem orientRoutine_runs (args : Fin 3 → TaggedPoint)
    (s : Store (predRegs polyOrient) 10)
    (hargs : ArgsLoaded
      (by change 3 * 3 + 1 ≤ (3 * 3 + 2) + Perturb.Fixed.file (predTape polyOrient); omega)
      args s) :
    ∃ t, PerturbCmp.orientRoutine.Runs s t (predClock polyOrient) s.size ∧
      t.heap = s.heap ∧
      t.reg outReg = .scalar (DCH.Perturb.Sparse.Physical.encode (decidePred polyOrient args)) := by
  obtain ⟨t, hr, hh, _, hout⟩ := PerturbCmp.predRoutine_runs polyOrient args s hargs
  exact ⟨t, hr, hh, hout⟩

/-! ### Symbolic marking and retirement (the ten-field interface)

The predicates in this section deliberately talk only about the physical
fields used by the marking pass.  They are useful independently of the
machine code: a point row owns fields `0..2`, a shortcut row owns endpoint
and link fields, and a patch list is a field-`4` chain.
-/

def TaggedPointRow (h : HeapFrame.Rows 10) (a : ℕ) (p : TaggedPoint) : Prop :=
  ∃ row, h.lookup a = some row ∧
    row 0 = .scalar p.pt.1 ∧
    row 1 = .scalar p.pt.2 ∧
    row 2 = .scalar (p.tag.code : ℝ)

def ShortcutRow (h : HeapFrame.Rows 10) (sAddr : ℕ) (s : SymShortcut)
    (prev next : Word) : Prop :=
  ∃ row aAddr bAddr, h.lookup sAddr = some row ∧
    row 0 = .ptr aAddr ∧ row 1 = .ptr bAddr ∧
    row 5 = prev ∧ row 6 = next ∧
    TaggedPointRow h aAddr s.a ∧ TaggedPointRow h bAddr s.b

def patchNextWord : List (ℕ × TaggedPoint) → Word
  | [] => .nil
  | (a, _) :: _ => .ptr a

def PatchListRows (h : HeapFrame.Rows 10) : Word → List (ℕ × TaggedPoint) → Prop
  | .nil, [] => True
  | .ptr a, (a', p) :: xs =>
      a = a' ∧
      ∃ row, h.lookup a = some row ∧
        row 0 = .scalar p.pt.1 ∧
        row 1 = .scalar p.pt.2 ∧
        row 2 = .scalar (p.tag.code : ℝ) ∧
        row 4 = patchNextWord xs ∧
        PatchListRows h (row 4) xs ∧
        (a' :: xs.map Prod.fst).Nodup
  | _, _ => False

end DCH.Unified.Merger.SymbolicApply

end


noncomputable section

/-! ### Concrete symbolic owner marking loop -/

namespace DCH.Unified.Merger.SymbolicApply

open DCH.Merger.Physical.BridgeCode (Atom)
open DCH.PointerMachine
open DCH.PointerMachine.Routine
open DCH.Unified.Merger.PerturbCmp

def expectedOwnerWord (c0 c1 c2 : Option (ℕ × SymShortcut))
    (p : DCH.Unified.Merger.PerturbCmp.TaggedPoint) : Word :=
  ((c0.toList ++ c1.toList ++ c2.toList).find? (fun x => strictlyAbove p x.2)).elim
    .nil (fun x => .ptr x.1)

def centerSurvived (c0 c1 c2 : Option (ℕ × SymShortcut))
    (patch : List (ℕ × DCH.Unified.Merger.PerturbCmp.TaggedPoint)) : Bool :=
  match c1 with
  | none => false
  | some (addr, _) => patch.any (fun x => expectedOwnerWord c0 c1 c2 x.2 == .ptr addr)

def patchMarkedHeap (c0 c1 c2 : Option (ℕ × SymShortcut)) (h : DCH.PointerMachine.HeapFrame.Rows 10)
    (patch : List (ℕ × DCH.Unified.Merger.PerturbCmp.TaggedPoint)) : DCH.PointerMachine.HeapFrame.Rows 10 :=
  patch.foldl (fun heap x =>
    match heap.lookup x.1 with
    | none => heap
    | some row => heap.insert x.1 (Function.update row 3 (expectedOwnerWord c0 c1 c2 x.2))) h

abbrev MarkRegs := predRegs polyOrient + 11

def markReg (i : Fin 11) : Fin MarkRegs := Fin.natAdd (predRegs polyOrient) i
def patchCurReg : Fin MarkRegs := markReg 0
def cand0Reg : Fin MarkRegs := markReg 1
def cand1Reg : Fin MarkRegs := markReg 2
def cand2Reg : Fin MarkRegs := markReg 3
def centerAliveReg : Fin MarkRegs := markReg 4
def winnerReg : Fin MarkRegs := markReg 5
def nilReg : Fin MarkRegs := markReg 6
def oneReg : Fin MarkRegs := markReg 7
def tmpReg : Fin MarkRegs := markReg 8
def ptrAReg : Fin MarkRegs := markReg 9
def ptrBReg : Fin MarkRegs := markReg 10

def markOrientEmbed : Fin (predRegs polyOrient) ↪ Fin MarkRegs where
  toFun := Fin.castAdd 11
  inj' := by intro a b h; exact Fin.castAdd_inj.mp h

def markAtom (a : Atom MarkRegs 10) : Routine MarkRegs 10 := a.code

def markRead (base : Fin MarkRegs) (f : Fin 10) (dst : Fin MarkRegs) : Routine MarkRegs 10 :=
  markAtom (.read base f dst)

def markWrite (base : Fin MarkRegs) (f : Fin 10) (src : Fin MarkRegs) : Routine MarkRegs 10 :=
  markAtom (.write base f src)

def markCopy (src dst : Fin MarkRegs) : Routine MarkRegs 10 :=
  markAtom (.assignment (.copy src dst))

def markConst (value : ℝ) (dst : Fin MarkRegs) : Routine MarkRegs 10 :=
  markAtom (.assignment (.constant value dst))

def markOutReg : Fin MarkRegs := Fin.castAdd 11 outReg

def orientArgsLoad : Routine MarkRegs 10 :=
  Routine.seq patchCurReg (markRead ptrAReg 0 ⟨1, by dsimp [MarkRegs]; omega⟩)
  (Routine.seq patchCurReg (markRead ptrAReg 1 ⟨2, by dsimp [MarkRegs]; omega⟩)
  (Routine.seq patchCurReg (markRead ptrAReg 2 ⟨3, by dsimp [MarkRegs]; omega⟩)
  (Routine.seq patchCurReg (markRead ptrBReg 0 ⟨4, by dsimp [MarkRegs]; omega⟩)
  (Routine.seq patchCurReg (markRead ptrBReg 1 ⟨5, by dsimp [MarkRegs]; omega⟩)
  (Routine.seq patchCurReg (markRead ptrBReg 2 ⟨6, by dsimp [MarkRegs]; omega⟩)
  (Routine.seq patchCurReg (markRead patchCurReg 0 ⟨7, by dsimp [MarkRegs]; omega⟩)
  (Routine.seq patchCurReg (markRead patchCurReg 1 ⟨8, by dsimp [MarkRegs]; omega⟩)
    (markRead patchCurReg 2 ⟨9, by dsimp [MarkRegs]; omega⟩))))))))

def testCandBody (candReg : Fin MarkRegs) : Routine MarkRegs 10 :=
  Routine.seq patchCurReg (markRead candReg 0 ptrAReg)
  (Routine.seq patchCurReg (markRead candReg 1 ptrBReg)
  (Routine.seq patchCurReg orientArgsLoad
  (Routine.seq patchCurReg (RegisterMap.program PerturbCmp.orientRoutine markOrientEmbed)
    (Routine.branch (.equal markOutReg oneReg)
      (markCopy candReg winnerReg) (markCopy winnerReg winnerReg)))))

def testCandRoutine (candReg : Fin MarkRegs) : Routine MarkRegs 10 :=
  Routine.branch (.equal winnerReg nilReg)
    (Routine.branch (.equal candReg nilReg)
      (markCopy winnerReg winnerReg) (testCandBody candReg))
    (markCopy winnerReg winnerReg)

def markStepRoutine : Routine MarkRegs 10 :=
  Routine.seq patchCurReg (markCopy nilReg winnerReg)
  (Routine.seq patchCurReg (testCandRoutine cand0Reg)
  (Routine.seq patchCurReg (testCandRoutine cand1Reg)
  (Routine.seq patchCurReg (testCandRoutine cand2Reg)
  (Routine.seq patchCurReg (markWrite patchCurReg 3 winnerReg)
  (Routine.seq patchCurReg
    (Routine.branch (.equal cand1Reg nilReg)
      (markCopy centerAliveReg centerAliveReg)
      (Routine.branch (.equal cand1Reg winnerReg)
        (markCopy oneReg centerAliveReg) (markCopy centerAliveReg centerAliveReg)))
    (Routine.seq patchCurReg (markRead patchCurReg 4 patchCurReg)
      (Routine.branch (.equal patchCurReg nilReg) (markCopy oneReg tmpReg) (markCopy nilReg tmpReg))))))))

def markInitClock : ℕ := 9
def markStepClock : ℕ := 97 + 3 * predClock polyOrient

def markPatchRoutine : Routine MarkRegs 10 :=
  Routine.seq patchCurReg (markAtom (.assignment (.clear nilReg)))
  (Routine.seq patchCurReg (markConst 1 oneReg)
  (Routine.seq patchCurReg (markConst 0 centerAliveReg)
    (Routine.seq patchCurReg
      (Routine.branch (.equal patchCurReg nilReg) (markCopy oneReg tmpReg) (markCopy nilReg tmpReg))
      (Routine.repeatWhile (.equal tmpReg nilReg) patchCurReg markStepRoutine))))

end DCH.Unified.Merger.SymbolicApply

end

noncomputable section

namespace DCH.Unified.Merger.SymbolicApply

open DCH.Merger.Physical.BridgeCode (Atom)
open DCH.PointerMachine
open DCH.PointerMachine.Routine

open DCH.Unified.Merger.PerturbCmp
open DCH.Perturb (HasSign)
open scoped Classical

theorem markAtom_runs {a : Atom MarkRegs 10} {s t : Store MarkRegs 10}
    (h : a.exec s = some t) : (markAtom a).Runs s t 1 s.size :=
  (Atom.sound h).1

theorem markRead_runs (base : Fin MarkRegs) (f : Fin 10) (dst : Fin MarkRegs)
    (s : Store MarkRegs 10) (addr : ℕ) (row : Fin 10 → Word)
    (hbase : s.reg base = .ptr addr) (hrow : s.heap.lookup addr = some row) :
    (markRead base f dst).Runs s (s.put dst (row f)) 1 s.size := by
  apply markAtom_runs
  simp [Atom.exec, hbase, hrow]

theorem markWrite_runs (base : Fin MarkRegs) (f : Fin 10) (src : Fin MarkRegs)
    (s : Store MarkRegs 10) (addr : ℕ) (row : Fin 10 → Word)
    (hbase : s.reg base = .ptr addr) (hrow : s.heap.lookup addr = some row) :
    (markWrite base f src).Runs s
      {s with heap := s.heap.insert addr (Function.update row f (s.reg src))} 1 s.size := by
  apply markAtom_runs
  simp [Atom.exec, hbase, hrow]

theorem markCopy_runs (src dst : Fin MarkRegs) (s : Store MarkRegs 10) :
    (markCopy src dst).Runs s (s.put dst (s.reg src)) 1 s.size := by
  apply markAtom_runs
  simp [Atom.exec, Assignment.eval, Store.put]

theorem markConst_runs (value : ℝ) (dst : Fin MarkRegs) (s : Store MarkRegs 10) :
    (markConst value dst).Runs s (s.put dst (.scalar value)) 1 s.size := by
  apply markAtom_runs
  simp [Atom.exec, Assignment.eval, Store.put]
private theorem put_reg_self (s : Store MarkRegs 10) (dst : Fin MarkRegs) (w : Word) :
    (s.put dst w).reg dst = w := by simp [Store.put]

private theorem put_reg_of_ne (s : Store MarkRegs 10) {dst r : Fin MarkRegs} (w : Word)
    (hne : r.val ≠ dst.val) : (s.put dst w).reg r = s.reg r := by
  simp [Store.put, Function.update_of_ne (fun h => hne (congrArg Fin.val h))]

/-- Physical storage invariant for one optional cached shortcut candidate. -/
def CandStored (h : HeapFrame.Rows 10) (w : Word) (cand : Option (ℕ × SymShortcut)) : Prop :=
  match cand with
  | none => w = .nil
  | some (addr, sc) => w = .ptr addr ∧ ∃ prev next, ShortcutRow h addr sc prev next

private theorem markReg_val (i : Fin 11) :
    (markReg i).val = predRegs polyOrient + i.val := by
  simp [markReg]

private theorem predRegs_orient_ge : 11 ≤ predRegs polyOrient := by
  change 11 ≤ (3 * 3 + 2) + Perturb.Fixed.file (predTape polyOrient)
  omega

private theorem markOrientEmbed_val (r : Fin (predRegs polyOrient)) :
    (markOrientEmbed r).val = r.val := rfl

private theorem markOrientEmbed_ne_markReg (r : Fin (predRegs polyOrient)) (i : Fin 11) :
    markOrientEmbed r ≠ markReg i := by
  intro h
  have hv := congrArg Fin.val h
  rw [markOrientEmbed_val, markReg_val] at hv
  omega

private theorem encode_eq_one_iff (o : Ordering) :
    DCH.Perturb.Sparse.Physical.encode o = 1 ↔ o = .gt := by
  cases o <;> norm_num [DCH.Perturb.Sparse.Physical.encode]

private theorem insert_update_keys (h : HeapFrame.Rows 10) {a : ℕ} {row : Fin 10 → Word}
    (hlk : h.lookup a = some row) (row' : Fin 10 → Word) :
    (h.insert a row').keys = h.keys := by
  have hmem : a ∈ h.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlk)
  ext k
  simp only [Finmap.mem_keys, Finmap.mem_insert]
  constructor
  · rintro (rfl | hk)
    · exact Finmap.mem_keys.mp hmem
    · exact hk
  · intro hk
    exact Or.inr hk

private theorem insert_update_field_preserves {h : HeapFrame.Rows 10} {a : ℕ} {row : Fin 10 → Word}
    (hlk : h.lookup a = some row) (f0 : Fin 10) (w : Word) {b : ℕ} {rb : Fin 10 → Word}
    (hlkb : h.lookup b = some rb) :
    ∃ rb', (h.insert a (Function.update row f0 w)).lookup b = some rb' ∧
      ∀ f : Fin 10, f ≠ f0 → rb' f = rb f := by
  by_cases hab : b = a
  · subst hab
    rw [hlk] at hlkb
    cases hlkb
    refine ⟨Function.update row f0 w, by simp [Finmap.lookup_insert], ?_⟩
    intro f hf
    exact Function.update_of_ne hf w row
  · refine ⟨rb, by rw [Finmap.lookup_insert_of_ne _ hab, hlkb], fun _ _ => rfl⟩

private theorem taggedPointRow_of_update_field {h : HeapFrame.Rows 10} {a : ℕ} {row : Fin 10 → Word}
    (hlk : h.lookup a = some row) {f0 : Fin 10} (hf0 : 3 ≤ f0.val) (w : Word)
    {b : ℕ} {p : TaggedPoint} (hp : TaggedPointRow h b p) :
    TaggedPointRow (h.insert a (Function.update row f0 w)) b p := by
  obtain ⟨rb, hrb, h0, h1, h2⟩ := hp
  obtain ⟨rb', hrb', hpres⟩ := insert_update_field_preserves hlk f0 w hrb
  refine ⟨rb', hrb', ?_, ?_, ?_⟩
  · rw [hpres 0 (fun e => by have := congrArg Fin.val e; dsimp at this; omega), h0]
  · rw [hpres 1 (fun e => by have := congrArg Fin.val e; dsimp at this; omega), h1]
  · rw [hpres 2 (fun e => by have := congrArg Fin.val e; dsimp at this; omega), h2]

private theorem shortcutRow_of_update_field3 {h : HeapFrame.Rows 10} {a : ℕ} {row : Fin 10 → Word}
    (hlk : h.lookup a = some row) (w : Word)
    {sAddr : ℕ} {sc : SymShortcut} {prev next : Word} (hs : ShortcutRow h sAddr sc prev next) :
    ShortcutRow (h.insert a (Function.update row 3 w)) sAddr sc prev next := by
  obtain ⟨rs, aAddr, bAddr, hrs, h0, h1, h5, h6, hA, hB⟩ := hs
  obtain ⟨rs', hrs', hpres⟩ := insert_update_field_preserves hlk 3 w hrs
  refine ⟨rs', aAddr, bAddr, hrs', ?_, ?_, ?_, ?_,
    taggedPointRow_of_update_field hlk (by decide) w hA,
    taggedPointRow_of_update_field hlk (by decide) w hB⟩
  · rw [hpres 0 (by decide), h0]
  · rw [hpres 1 (by decide), h1]
  · rw [hpres 5 (by decide), h5]
  · rw [hpres 6 (by decide), h6]

private theorem candStored_of_update_field3 {h : HeapFrame.Rows 10} {a : ℕ} {row : Fin 10 → Word}
    (hlk : h.lookup a = some row) (w : Word) {wc : Word} {cand : Option (ℕ × SymShortcut)}
    (hc : CandStored h wc cand) :
    CandStored (h.insert a (Function.update row 3 w)) wc cand := by
  cases cand with
  | none => exact hc
  | some x =>
    obtain ⟨hw, prev, next, hs⟩ := hc
    exact ⟨hw, prev, next, shortcutRow_of_update_field3 hlk w hs⟩

private theorem branch_eq_true_runs {R : ℕ} {x y : Fin R} {P Q : Routine R 10}
    {s t : Store R 10} {k p : ℕ}
    (heq : s.reg x = s.reg y) (run : P.Runs s t k p) :
    (Routine.branch (.equal x y) P Q).Runs s t (k + 1) (max s.size p) :=
  Routine.branch_runs (b := true) (by simp [Comparison.target, heq]) run

private theorem branch_eq_false_runs {R : ℕ} {x y : Fin R} {P Q : Routine R 10}
    {s t : Store R 10} {k p : ℕ}
    (hne : s.reg x ≠ s.reg y) (run : Q.Runs s t k p) :
    (Routine.branch (.equal x y) P Q).Runs s t (k + 1) (max s.size p) :=
  Routine.branch_runs (b := false) (by simp [Comparison.target, hne]) run

private theorem patchListRows_of_update_field {h : HeapFrame.Rows 10} {a : ℕ} {row : Fin 10 → Word}
    (hlk : h.lookup a = some row) {f0 : Fin 10} (hf0 : f0 = 3 ∨ 5 ≤ f0.val) (w : Word)
    {wp : Word} {xs : List (ℕ × TaggedPoint)} (hp : PatchListRows h wp xs) :
    PatchListRows (h.insert a (Function.update row f0 w)) wp xs := by
  induction xs generalizing wp with
  | nil =>
    cases wp with
    | nil => trivial
    | ptr _ | scalar _ => exact False.elim hp
  | cons x xs ih =>
    cases wp with
    | nil | scalar _ => simp [PatchListRows] at hp
    | ptr b =>
      obtain ⟨rfl, rb, hrb, h0, h1, h2, h4, hrest, hnd⟩ := hp
      obtain ⟨rb', hrb', hpres⟩ := insert_update_field_preserves hlk f0 w hrb
      have hne0 : (0 : Fin 10) ≠ f0 := fun e => by
        rcases hf0 with rfl | hge
        · exact absurd e (by decide)
        · have := congrArg Fin.val e; dsimp at this; omega
      have hne1 : (1 : Fin 10) ≠ f0 := fun e => by
        rcases hf0 with rfl | hge
        · exact absurd e (by decide)
        · have := congrArg Fin.val e; dsimp at this; omega
      have hne2 : (2 : Fin 10) ≠ f0 := fun e => by
        rcases hf0 with rfl | hge
        · exact absurd e (by decide)
        · have := congrArg Fin.val e; dsimp at this; omega
      have hne4 : (4 : Fin 10) ≠ f0 := fun e => by
        rcases hf0 with rfl | hge
        · exact absurd e (by decide)
        · have := congrArg Fin.val e; dsimp at this; omega
      refine ⟨rfl, rb', hrb', by rw [hpres 0 hne0, h0], by rw [hpres 1 hne1, h1],
        by rw [hpres 2 hne2, h2], by rw [hpres 4 hne4, h4], ?_, hnd⟩
      rw [hpres 4 hne4]
      exact ih hrest

private theorem patchListRows_head_word {h : HeapFrame.Rows 10} {w : Word}
    {xs : List (ℕ × TaggedPoint)} (hp : PatchListRows h w xs) :
    w = patchNextWord xs := by
  cases xs with
  | nil =>
    cases w <;> simp [PatchListRows, patchNextWord] at hp ⊢
  | cons x xs =>
    cases w <;> simp [PatchListRows, patchNextWord] at hp ⊢
    exact hp.1

/-! ### Stage 1 proofs: `orientArgsLoad_runs` through `markPatchRoutine_runs` -/

theorem orientArgsLoad_runs (s : Store MarkRegs 10) (aAddr bAddr pAddr : ℕ)
    (pa pb pv : TaggedPoint)
    (hA : s.reg ptrAReg = .ptr aAddr) (hB : s.reg ptrBReg = .ptr bAddr)
    (hP : s.reg patchCurReg = .ptr pAddr)
    (hRowA : TaggedPointRow s.heap aAddr pa)
    (hRowB : TaggedPointRow s.heap bAddr pb)
    (hRowP : TaggedPointRow s.heap pAddr pv) :
    ∃ t, orientArgsLoad.Runs s t 17 s.size ∧
      t.heap = s.heap ∧
      ArgsLoaded
        (by change 3 * 3 + 1 ≤ (3 * 3 + 2) + Perturb.Fixed.file (predTape polyOrient); omega)
        ![pa, pb, pv] (RegisterMap.gather markOrientEmbed t) ∧
      ∀ i : Fin 11, t.reg (markReg i) = s.reg (markReg i) := by
  obtain ⟨rA, hlA, hAx, hAy, hAt⟩ := hRowA
  obtain ⟨rB, hlB, hBx, hBy, hBt⟩ := hRowB
  obtain ⟨rP, hlP, hPx, hPy, hPt⟩ := hRowP
  have hge := predRegs_orient_ge
  let d1 : Fin MarkRegs := ⟨1, by dsimp [MarkRegs]; omega⟩
  let d2 : Fin MarkRegs := ⟨2, by dsimp [MarkRegs]; omega⟩
  let d3 : Fin MarkRegs := ⟨3, by dsimp [MarkRegs]; omega⟩
  let d4 : Fin MarkRegs := ⟨4, by dsimp [MarkRegs]; omega⟩
  let d5 : Fin MarkRegs := ⟨5, by dsimp [MarkRegs]; omega⟩
  let d6 : Fin MarkRegs := ⟨6, by dsimp [MarkRegs]; omega⟩
  let d7 : Fin MarkRegs := ⟨7, by dsimp [MarkRegs]; omega⟩
  let d8 : Fin MarkRegs := ⟨8, by dsimp [MarkRegs]; omega⟩
  let d9 : Fin MarkRegs := ⟨9, by dsimp [MarkRegs]; omega⟩
  let s1 := s.put d1 (rA 0)
  let s2 := s1.put d2 (rA 1)
  let s3 := s2.put d3 (rA 2)
  let s4 := s3.put d4 (rB 0)
  let s5 := s4.put d5 (rB 1)
  let s6 := s5.put d6 (rB 2)
  let s7 := s6.put d7 (rP 0)
  let s8 := s7.put d8 (rP 1)
  let s9 := s8.put d9 (rP 2)
  have hne_mark (i : Fin 11) {d : Fin MarkRegs} (hd : d.val ≤ 9) : (markReg i).val ≠ d.val := by
    rw [markReg_val]; omega
  have hr1 : (markRead ptrAReg 0 d1).Runs s s1 1 s.size := markRead_runs ptrAReg 0 d1 s aAddr rA hA hlA
  have hr2 : (markRead ptrAReg 1 d2).Runs s1 s2 1 s.size :=
    markRead_runs ptrAReg 1 d2 s1 aAddr rA (by
      dsimp only [s1, ptrAReg]
      rw [put_reg_of_ne _ _ (hne_mark 9 (by simp [d1]))]; exact hA) hlA
  have hr3 : (markRead ptrAReg 2 d3).Runs s2 s3 1 s.size :=
    markRead_runs ptrAReg 2 d3 s2 aAddr rA (by
      dsimp only [s2, s1, ptrAReg]
      rw [put_reg_of_ne _ _ (hne_mark 9 (by simp [d2])),
          put_reg_of_ne _ _ (hne_mark 9 (by simp [d1]))]; exact hA) hlA
  have hr4 : (markRead ptrBReg 0 d4).Runs s3 s4 1 s.size :=
    markRead_runs ptrBReg 0 d4 s3 bAddr rB (by
      dsimp only [s3, s2, s1, ptrBReg]
      rw [put_reg_of_ne _ _ (hne_mark 10 (by simp [d3])),
          put_reg_of_ne _ _ (hne_mark 10 (by simp [d2])),
          put_reg_of_ne _ _ (hne_mark 10 (by simp [d1]))]; exact hB) hlB
  have hr5 : (markRead ptrBReg 1 d5).Runs s4 s5 1 s.size :=
    markRead_runs ptrBReg 1 d5 s4 bAddr rB (by
      dsimp only [s4, s3, s2, s1, ptrBReg]
      rw [put_reg_of_ne _ _ (hne_mark 10 (by simp [d4])),
          put_reg_of_ne _ _ (hne_mark 10 (by simp [d3])),
          put_reg_of_ne _ _ (hne_mark 10 (by simp [d2])),
          put_reg_of_ne _ _ (hne_mark 10 (by simp [d1]))]; exact hB) hlB
  have hr6 : (markRead ptrBReg 2 d6).Runs s5 s6 1 s.size :=
    markRead_runs ptrBReg 2 d6 s5 bAddr rB (by
      dsimp only [s5, s4, s3, s2, s1, ptrBReg]
      rw [put_reg_of_ne _ _ (hne_mark 10 (by simp [d5])),
          put_reg_of_ne _ _ (hne_mark 10 (by simp [d4])),
          put_reg_of_ne _ _ (hne_mark 10 (by simp [d3])),
          put_reg_of_ne _ _ (hne_mark 10 (by simp [d2])),
          put_reg_of_ne _ _ (hne_mark 10 (by simp [d1]))]; exact hB) hlB
  have hr7 : (markRead patchCurReg 0 d7).Runs s6 s7 1 s.size :=
    markRead_runs patchCurReg 0 d7 s6 pAddr rP (by
      dsimp only [s6, s5, s4, s3, s2, s1, patchCurReg]
      rw [put_reg_of_ne _ _ (hne_mark 0 (by simp [d6])),
          put_reg_of_ne _ _ (hne_mark 0 (by simp [d5])),
          put_reg_of_ne _ _ (hne_mark 0 (by simp [d4])),
          put_reg_of_ne _ _ (hne_mark 0 (by simp [d3])),
          put_reg_of_ne _ _ (hne_mark 0 (by simp [d2])),
          put_reg_of_ne _ _ (hne_mark 0 (by simp [d1]))]; exact hP) hlP
  have hr8 : (markRead patchCurReg 1 d8).Runs s7 s8 1 s.size :=
    markRead_runs patchCurReg 1 d8 s7 pAddr rP (by
      dsimp only [s7, s6, s5, s4, s3, s2, s1, patchCurReg]
      rw [put_reg_of_ne _ _ (hne_mark 0 (by simp [d7])),
          put_reg_of_ne _ _ (hne_mark 0 (by simp [d6])),
          put_reg_of_ne _ _ (hne_mark 0 (by simp [d5])),
          put_reg_of_ne _ _ (hne_mark 0 (by simp [d4])),
          put_reg_of_ne _ _ (hne_mark 0 (by simp [d3])),
          put_reg_of_ne _ _ (hne_mark 0 (by simp [d2])),
          put_reg_of_ne _ _ (hne_mark 0 (by simp [d1]))]; exact hP) hlP
  have hr9 : (markRead patchCurReg 2 d9).Runs s8 s9 1 s.size :=
    markRead_runs patchCurReg 2 d9 s8 pAddr rP (by
      dsimp only [s8, s7, s6, s5, s4, s3, s2, s1, patchCurReg]
      rw [put_reg_of_ne _ _ (hne_mark 0 (by simp [d8])),
          put_reg_of_ne _ _ (hne_mark 0 (by simp [d7])),
          put_reg_of_ne _ _ (hne_mark 0 (by simp [d6])),
          put_reg_of_ne _ _ (hne_mark 0 (by simp [d5])),
          put_reg_of_ne _ _ (hne_mark 0 (by simp [d4])),
          put_reg_of_ne _ _ (hne_mark 0 (by simp [d3])),
          put_reg_of_ne _ _ (hne_mark 0 (by simp [d2])),
          put_reg_of_ne _ _ (hne_mark 0 (by simp [d1]))]; exact hP) hlP
  have hall :=
    Routine.seq_runs patchCurReg hr1
    (Routine.seq_runs patchCurReg hr2
    (Routine.seq_runs patchCurReg hr3
    (Routine.seq_runs patchCurReg hr4
    (Routine.seq_runs patchCurReg hr5
    (Routine.seq_runs patchCurReg hr6
    (Routine.seq_runs patchCurReg hr7
    (Routine.seq_runs patchCurReg hr8 hr9)))))))
  refine ⟨s9, by simpa only [orientArgsLoad, max_self] using hall, rfl, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨?_, ?_, ?_⟩
      · change s9.reg d1 = .scalar pa.pt.1
        simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1]
        rw [put_reg_of_ne _ _ (by simp [d1, d9]),
            put_reg_of_ne _ _ (by simp [d1, d8]),
            put_reg_of_ne _ _ (by simp [d1, d7]),
            put_reg_of_ne _ _ (by simp [d1, d6]),
            put_reg_of_ne _ _ (by simp [d1, d5]),
            put_reg_of_ne _ _ (by simp [d1, d4]),
            put_reg_of_ne _ _ (by simp [d1, d3]),
            put_reg_of_ne _ _ (by simp [d1, d2]), put_reg_self, hAx]
      · change s9.reg d2 = .scalar pa.pt.2
        simp only [s9, s8, s7, s6, s5, s4, s3, s2]
        rw [put_reg_of_ne _ _ (by simp [d2, d9]),
            put_reg_of_ne _ _ (by simp [d2, d8]),
            put_reg_of_ne _ _ (by simp [d2, d7]),
            put_reg_of_ne _ _ (by simp [d2, d6]),
            put_reg_of_ne _ _ (by simp [d2, d5]),
            put_reg_of_ne _ _ (by simp [d2, d4]),
            put_reg_of_ne _ _ (by simp [d2, d3]), put_reg_self, hAy]
      · change s9.reg d3 = .scalar (pa.tag.code : ℝ)
        simp only [s9, s8, s7, s6, s5, s4, s3]
        rw [put_reg_of_ne _ _ (by simp [d3, d9]),
            put_reg_of_ne _ _ (by simp [d3, d8]),
            put_reg_of_ne _ _ (by simp [d3, d7]),
            put_reg_of_ne _ _ (by simp [d3, d6]),
            put_reg_of_ne _ _ (by simp [d3, d5]),
            put_reg_of_ne _ _ (by simp [d3, d4]), put_reg_self, hAt]
    · refine ⟨?_, ?_, ?_⟩
      · change s9.reg d4 = .scalar pb.pt.1
        simp only [s9, s8, s7, s6, s5, s4]
        rw [put_reg_of_ne _ _ (by simp [d4, d9]),
            put_reg_of_ne _ _ (by simp [d4, d8]),
            put_reg_of_ne _ _ (by simp [d4, d7]),
            put_reg_of_ne _ _ (by simp [d4, d6]),
            put_reg_of_ne _ _ (by simp [d4, d5]), put_reg_self, hBx]
      · change s9.reg d5 = .scalar pb.pt.2
        simp only [s9, s8, s7, s6, s5]
        rw [put_reg_of_ne _ _ (by simp [d5, d9]),
            put_reg_of_ne _ _ (by simp [d5, d8]),
            put_reg_of_ne _ _ (by simp [d5, d7]),
            put_reg_of_ne _ _ (by simp [d5, d6]), put_reg_self, hBy]
      · change s9.reg d6 = .scalar (pb.tag.code : ℝ)
        simp only [s9, s8, s7, s6]
        rw [put_reg_of_ne _ _ (by simp [d6, d9]),
            put_reg_of_ne _ _ (by simp [d6, d8]),
            put_reg_of_ne _ _ (by simp [d6, d7]), put_reg_self, hBt]
    · refine ⟨?_, ?_, ?_⟩
      · change s9.reg d7 = .scalar pv.pt.1
        simp only [s9, s8, s7]
        rw [put_reg_of_ne _ _ (by simp [d7, d9]),
            put_reg_of_ne _ _ (by simp [d7, d8]), put_reg_self, hPx]
      · change s9.reg d8 = .scalar pv.pt.2
        simp only [s9, s8]
        rw [put_reg_of_ne _ _ (by simp [d8, d9]), put_reg_self, hPy]
      · change s9.reg d9 = .scalar (pv.tag.code : ℝ)
        simp only [s9]
        rw [put_reg_self, hPt]
  · intro i
    simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1]
    rw [put_reg_of_ne _ _ (hne_mark i (by simp [d9])),
        put_reg_of_ne _ _ (hne_mark i (by simp [d8])),
        put_reg_of_ne _ _ (hne_mark i (by simp [d7])),
        put_reg_of_ne _ _ (hne_mark i (by simp [d6])),
        put_reg_of_ne _ _ (hne_mark i (by simp [d5])),
        put_reg_of_ne _ _ (hne_mark i (by simp [d4])),
        put_reg_of_ne _ _ (hne_mark i (by simp [d3])),
        put_reg_of_ne _ _ (hne_mark i (by simp [d2])),
        put_reg_of_ne _ _ (hne_mark i (by simp [d1]))]

theorem testCandBody_runs (candReg : Fin MarkRegs)
    (hcandLo : predRegs polyOrient + 1 ≤ candReg.val)
    (hcandHi : candReg.val ≤ predRegs polyOrient + 3)
    (s : Store MarkRegs 10) (sAddr pAddr : ℕ) (sc : SymShortcut) (p : TaggedPoint)
    (hcand : s.reg candReg = .ptr sAddr)
    (hcur : s.reg patchCurReg = .ptr pAddr)
    (hone : s.reg oneReg = .scalar 1)
    (hSc : ∃ prev next, ShortcutRow s.heap sAddr sc prev next)
    (hP : TaggedPointRow s.heap pAddr p) :
    ∃ t, (testCandBody candReg).Runs s t (25 + predClock polyOrient) s.size ∧
      t.heap = s.heap ∧
      t.reg winnerReg = (if strictlyAbove p sc then .ptr sAddr else s.reg winnerReg) ∧
      ∀ i : Fin 11, i.val ≠ 5 → i.val ≠ 9 → i.val ≠ 10 →
        t.reg (markReg i) = s.reg (markReg i) := by
  obtain ⟨prev, next, sRow, aAddr, bAddr, hsLk, hs0, hs1, _, _, hRowA, hRowB⟩ := hSc
  have hcandNeA : candReg.val ≠ ptrAReg.val := by rw [ptrAReg, markReg_val]; omega
  let s1 := s.put ptrAReg (sRow 0)
  have hr1 : (markRead candReg 0 ptrAReg).Runs s s1 1 s.size :=
    markRead_runs candReg 0 ptrAReg s sAddr sRow hcand hsLk
  have hcand1 : s1.reg candReg = .ptr sAddr := by
    rw [put_reg_of_ne _ _ hcandNeA, hcand]
  let s2 := s1.put ptrBReg (sRow 1)
  have hr2 : (markRead candReg 1 ptrBReg).Runs s1 s2 1 s.size :=
    markRead_runs candReg 1 ptrBReg s1 sAddr sRow hcand1 hsLk
  have hs2A : s2.reg ptrAReg = .ptr aAddr := by
    rw [put_reg_of_ne _ _ (by simp [ptrAReg, ptrBReg, markReg_val]), put_reg_self, hs0]
  have hs2B : s2.reg ptrBReg = .ptr bAddr := by
    rw [put_reg_self, hs1]
  have hs2P : s2.reg patchCurReg = .ptr pAddr := by
    rw [put_reg_of_ne _ _ (by simp [patchCurReg, ptrBReg, markReg_val]),
        put_reg_of_ne _ _ (by simp [patchCurReg, ptrAReg, markReg_val]), hcur]
  obtain ⟨s3, hr3, hh3, hargs3, hpres3⟩ :=
    orientArgsLoad_runs s2 aAddr bAddr pAddr sc.a sc.b p hs2A hs2B hs2P hRowA hRowB hP
  let base3 := RegisterMap.gather markOrientEmbed s3
  obtain ⟨base4, hrBase4, hhBase4, hout4⟩ := orientRoutine_runs ![sc.a, sc.b, p] base3 hargs3
  have hr4' := RegisterMap.runs PerturbCmp.orientRoutine markOrientEmbed s3.reg hrBase4
  rw [RegisterMap.store_gather] at hr4'
  let s4 := RegisterMap.store markOrientEmbed s3.reg base4
  have hh4 : s4.heap = s.heap := hhBase4.trans hh3
  have hsz3 : s3.size = s.size := congrArg (fun h => h.keys.card) hh3
  have hszBase3 : base3.size = s.size := hsz3
  have hsz4 : s4.size = s.size := congrArg (fun h => h.keys.card) hh4
  have hr4 : (RegisterMap.program PerturbCmp.orientRoutine markOrientEmbed).Runs s3 s4
      (predClock polyOrient) s.size := by
    change (RegisterMap.program PerturbCmp.orientRoutine markOrientEmbed).Runs s3 s4
      (predClock polyOrient) base3.size at hr4'
    rwa [hszBase3] at hr4'
  have hmark4 (i : Fin 11) : s4.reg (markReg i) = s3.reg (markReg i) :=
    RegisterMap.outside markOrientEmbed s3.reg base4.reg (fun r => markOrientEmbed_ne_markReg r i)
  have hs4Mark (i : Fin 11) (h9 : i.val ≠ 9) (h10 : i.val ≠ 10) :
      s4.reg (markReg i) = s.reg (markReg i) := by
    rw [hmark4 i, hpres3 i]
    simp only [s2, s1]
    rw [put_reg_of_ne _ _ (by simp [ptrBReg, markReg_val]; omega),
        put_reg_of_ne _ _ (by simp [ptrAReg, markReg_val]; omega)]
  have hs4Cand : s4.reg candReg = .ptr sAddr := by
    let ci : Fin 11 := ⟨candReg.val - predRegs polyOrient, by omega⟩
    have hci : candReg = markReg ci := Fin.ext (by simp [ci, markReg_val]; omega)
    rw [hci, hs4Mark ci (by dsimp [ci]; omega) (by dsimp [ci]; omega), ← hci, hcand]
  have hs4One : s4.reg oneReg = .scalar 1 := (hs4Mark 7 (by decide) (by decide)).trans hone
  have hs4Win : s4.reg winnerReg = s.reg winnerReg := hs4Mark 5 (by decide) (by decide)
  have hs4Out : s4.reg markOutReg =
      .scalar (DCH.Perturb.Sparse.Physical.encode (decidePred polyOrient ![sc.a, sc.b, p])) := by
    change RegisterMap.words markOrientEmbed s3.reg base4.reg (markOrientEmbed outReg) = _
    rw [RegisterMap.inside, hout4]
  have heqIff : s4.reg markOutReg = s4.reg oneReg ↔ strictlyAbove p sc = true := by
    rw [hs4Out, hs4One]
    simp only [Word.scalar.injEq, encode_eq_one_iff, strictlyAbove, beq_iff_eq]
  by_cases hgt : strictlyAbove p sc = true
  · let t := s4.put winnerReg (s4.reg candReg)
    have hcp : (markCopy candReg winnerReg).Runs s4 t 1 s.size := by
      simpa only [hsz4] using markCopy_runs candReg winnerReg s4
    have hbr := branch_eq_true_runs (P := markCopy candReg winnerReg)
      (Q := markCopy winnerReg winnerReg) (heqIff.mpr hgt) hcp
    have hall := Routine.seq_runs patchCurReg hr1
      (Routine.seq_runs patchCurReg hr2
      (Routine.seq_runs patchCurReg (by simpa only [show s2.size = s.size from rfl] using hr3)
      (Routine.seq_runs patchCurReg hr4 (by simpa only [hsz4, max_self] using hbr))))
    refine ⟨t, ?_, hh4, ?_, ?_⟩
    · exact hall.mono (by omega) (by simp)
    · simp only [t, hgt, ↓reduceIte, put_reg_self, hs4Cand]
    · intro i h5 h9 h10
      rw [put_reg_of_ne _ _ (by simp [winnerReg, markReg_val]; omega)]
      exact hs4Mark i h9 h10
  · have hne : s4.reg markOutReg ≠ s4.reg oneReg := fun h => hgt (heqIff.mp h)
    let t := s4.put winnerReg (s4.reg winnerReg)
    have hcp : (markCopy winnerReg winnerReg).Runs s4 t 1 s.size := by
      simpa only [hsz4] using markCopy_runs winnerReg winnerReg s4
    have hbr := branch_eq_false_runs (P := markCopy candReg winnerReg)
      (Q := markCopy winnerReg winnerReg) hne hcp
    have hall := Routine.seq_runs patchCurReg hr1
      (Routine.seq_runs patchCurReg hr2
      (Routine.seq_runs patchCurReg (by simpa only [show s2.size = s.size from rfl] using hr3)
      (Routine.seq_runs patchCurReg hr4 (by simpa only [hsz4, max_self] using hbr))))
    refine ⟨t, ?_, hh4, ?_, ?_⟩
    · exact hall.mono (by omega) (by simp)
    · simp only [t, hgt, Bool.false_eq_true, ↓reduceIte, put_reg_self, hs4Win]
    · intro i h5 h9 h10
      rw [put_reg_of_ne _ _ (by simp [winnerReg, markReg_val]; omega)]
      exact hs4Mark i h9 h10

def stepOwner (cur : Word) (cand : Option (ℕ × SymShortcut)) (p : TaggedPoint) : Word :=
  if cur = .nil then
    match cand with
    | none => .nil
    | some (addr, sc) => if strictlyAbove p sc then .ptr addr else .nil
  else cur

private theorem stepOwner_three (c0 c1 c2 : Option (ℕ × SymShortcut)) (p : TaggedPoint) :
    stepOwner (stepOwner (stepOwner .nil c0 p) c1 p) c2 p = expectedOwnerWord c0 c1 c2 p := by
  cases c0 with
  | none =>
    cases c1 with
    | none =>
      cases c2 with
      | none => simp [stepOwner, expectedOwnerWord]
      | some x2 => cases h2 : strictlyAbove p x2.2 <;> simp [stepOwner, expectedOwnerWord, h2]
    | some x1 =>
      cases h1 : strictlyAbove p x1.2 <;> cases c2 with
      | none => simp [stepOwner, expectedOwnerWord, h1]
      | some x2 => cases h2 : strictlyAbove p x2.2 <;> simp [stepOwner, expectedOwnerWord, h1, h2]
  | some x0 =>
    cases h0 : strictlyAbove p x0.2 <;> cases c1 with
    | none =>
      cases c2 with
      | none => simp [stepOwner, expectedOwnerWord, h0]
      | some x2 => cases h2 : strictlyAbove p x2.2 <;> simp [stepOwner, expectedOwnerWord, h0, h2]
    | some x1 =>
      cases h1 : strictlyAbove p x1.2 <;> cases c2 with
      | none => simp [stepOwner, expectedOwnerWord, h0, h1]
      | some x2 => cases h2 : strictlyAbove p x2.2 <;> simp [stepOwner, expectedOwnerWord, h0, h1, h2]

theorem testCandRoutine_runs (candReg : Fin MarkRegs)
    (hcandLo : predRegs polyOrient + 1 ≤ candReg.val)
    (hcandHi : candReg.val ≤ predRegs polyOrient + 3)
    (s : Store MarkRegs 10) (pAddr : ℕ) (p : TaggedPoint) (cand : Option (ℕ × SymShortcut))
    (hnil : s.reg nilReg = .nil) (hone : s.reg oneReg = .scalar 1)
    (hcur : s.reg patchCurReg = .ptr pAddr)
    (hP : TaggedPointRow s.heap pAddr p)
    (hCand : CandStored s.heap (s.reg candReg) cand) :
    ∃ t, (testCandRoutine candReg).Runs s t (27 + predClock polyOrient) s.size ∧
      t.heap = s.heap ∧
      t.reg winnerReg = stepOwner (s.reg winnerReg) cand p ∧
      ∀ i : Fin 11, i.val ≠ 5 → i.val ≠ 9 → i.val ≠ 10 →
        t.reg (markReg i) = s.reg (markReg i) := by
  by_cases hwin : s.reg winnerReg = .nil
  · have heq1 : s.reg winnerReg = s.reg nilReg := hwin.trans hnil.symm
    cases cand with
    | none =>
      have hcNil : s.reg candReg = .nil := hCand
      let t := s.put winnerReg (s.reg winnerReg)
      have hcp := markCopy_runs winnerReg winnerReg s
      have hbr2 := branch_eq_true_runs (P := markCopy winnerReg winnerReg)
        (Q := testCandBody candReg) (hcNil.trans hnil.symm) hcp
      have hbr1 := branch_eq_true_runs
        (P := Routine.branch (.equal candReg nilReg) (markCopy winnerReg winnerReg) (testCandBody candReg))
        (Q := markCopy winnerReg winnerReg) heq1 hbr2
      refine ⟨t, hbr1.mono (by omega) (by simp), rfl, ?_, ?_⟩
      · simp [t, stepOwner, hwin, put_reg_self]
      · intro i h5 _ _
        exact put_reg_of_ne _ _ (by simp [winnerReg, markReg_val]; omega)
    | some x =>
      rcases x with ⟨sAddr, sc⟩
      obtain ⟨hcPtr, hSc⟩ := hCand
      have hne2 : s.reg candReg ≠ s.reg nilReg := by rw [hcPtr, hnil]; simp
      obtain ⟨t, hbody, hheap, htw, hpres⟩ :=
        testCandBody_runs candReg hcandLo hcandHi s sAddr pAddr sc p hcPtr hcur hone hSc hP
      have hbr2 := branch_eq_false_runs (P := markCopy winnerReg winnerReg)
        (Q := testCandBody candReg) hne2 hbody
      have hbr1 := branch_eq_true_runs
        (P := Routine.branch (.equal candReg nilReg) (markCopy winnerReg winnerReg) (testCandBody candReg))
        (Q := markCopy winnerReg winnerReg) heq1 hbr2
      refine ⟨t, hbr1.mono (by omega) (by simp), hheap, ?_, hpres⟩
      simp [stepOwner, hwin, htw]
  · have hne1 : s.reg winnerReg ≠ s.reg nilReg := by rw [hnil]; exact hwin
    let t := s.put winnerReg (s.reg winnerReg)
    have hcp := markCopy_runs winnerReg winnerReg s
    have hbr1 := branch_eq_false_runs
      (P := Routine.branch (.equal candReg nilReg) (markCopy winnerReg winnerReg) (testCandBody candReg))
      (Q := markCopy winnerReg winnerReg) hne1 hcp
    refine ⟨t, hbr1.mono (by omega) (by simp), rfl, ?_, ?_⟩
    · simp [t, stepOwner, hwin, put_reg_self]
    · intro i h5 _ _
      exact put_reg_of_ne _ _ (by simp [winnerReg, markReg_val]; omega)

def nextAlive (alive : Bool) (c0 c1 c2 : Option (ℕ × SymShortcut)) (p : TaggedPoint) : Bool :=
  alive || match c1 with
    | none => false
    | some (addr, _) => expectedOwnerWord c0 c1 c2 p == .ptr addr

theorem markStepRoutine_runs (s : Store MarkRegs 10) (pAddr : ℕ) (p : TaggedPoint)
    (rest : List (ℕ × TaggedPoint)) (c0 c1 c2 : Option (ℕ × SymShortcut)) (alive : Bool)
    (hcur : s.reg patchCurReg = .ptr pAddr)
    (hnil : s.reg nilReg = .nil) (hone : s.reg oneReg = .scalar 1)
    (halive : s.reg centerAliveReg = .scalar (if alive then 1 else 0))
    (hc0 : CandStored s.heap (s.reg cand0Reg) c0)
    (hc1 : CandStored s.heap (s.reg cand1Reg) c1)
    (hc2 : CandStored s.heap (s.reg cand2Reg) c2)
    (hPatch : PatchListRows s.heap (.ptr pAddr) ((pAddr, p) :: rest)) :
    ∃ t, markStepRoutine.Runs s t markStepClock s.size ∧
      t.heap = (match s.heap.lookup pAddr with
        | none => s.heap
        | some row => s.heap.insert pAddr (Function.update row 3 (expectedOwnerWord c0 c1 c2 p))) ∧
      t.size = s.size ∧
      t.reg patchCurReg = patchNextWord rest ∧
      t.reg tmpReg = (if rest.isEmpty then .scalar 1 else .nil) ∧
      t.reg centerAliveReg = .scalar (if nextAlive alive c0 c1 c2 p then 1 else 0) ∧
      t.reg cand0Reg = s.reg cand0Reg ∧
      t.reg cand1Reg = s.reg cand1Reg ∧
      t.reg cand2Reg = s.reg cand2Reg ∧
      t.reg nilReg = .nil ∧
      t.reg oneReg = .scalar 1 ∧
      PatchListRows t.heap (patchNextWord rest) rest ∧
      CandStored t.heap (t.reg cand0Reg) c0 ∧
      CandStored t.heap (t.reg cand1Reg) c1 ∧
      CandStored t.heap (t.reg cand2Reg) c2 := by
  obtain ⟨_, pRow, hpLk, hpx, hpy, hpt, hpNext, hRestPatch, _⟩ := hPatch
  have hProw : TaggedPointRow s.heap pAddr p := ⟨pRow, hpLk, hpx, hpy, hpt⟩
  -- Step 1: winnerReg := nilReg
  let s1 := s.put winnerReg (s.reg nilReg)
  have hh1 : s1.heap = s.heap := rfl
  have hr1 : (markCopy nilReg winnerReg).Runs s s1 1 s.size := markCopy_runs nilReg winnerReg s
  have hs1Win : s1.reg winnerReg = .nil := by rw [put_reg_self, hnil]
  have hs1Mark (i : Fin 11) (h5 : i.val ≠ 5) : s1.reg (markReg i) = s.reg (markReg i) :=
    put_reg_of_ne _ _ (by simp [winnerReg, markReg_val]; omega)
  -- Step 2: testCandRoutine cand0Reg
  obtain ⟨s2, hr2, hh2, hs2Win, hpres2⟩ :=
    testCandRoutine_runs cand0Reg (by simp [cand0Reg, markReg_val]) (by simp [cand0Reg, markReg_val])
      s1 pAddr p c0
      ((hs1Mark 6 (by decide)).trans hnil)
      ((hs1Mark 7 (by decide)).trans hone)
      ((hs1Mark 0 (by decide)).trans hcur)
      hProw (by rw [hh1, show s1.reg cand0Reg = s.reg cand0Reg from hs1Mark 1 (by decide)]; exact hc0)
  have hs2Mark (i : Fin 11) (h5 : i.val ≠ 5) (h9 : i.val ≠ 9) (h10 : i.val ≠ 10) :
      s2.reg (markReg i) = s.reg (markReg i) :=
    (hpres2 i h5 h9 h10).trans (hs1Mark i h5)
  have hh2s : s2.heap = s.heap := hh2.trans hh1
  have hsz2 : s2.size = s.size := congrArg (fun h => h.keys.card) hh2s
  -- Step 3: testCandRoutine cand1Reg
  obtain ⟨s3, hr3, hh3, hs3Win, hpres3⟩ :=
    testCandRoutine_runs cand1Reg (by simp [cand1Reg, markReg_val]) (by simp [cand1Reg, markReg_val])
      s2 pAddr p c1
      ((hs2Mark 6 (by decide) (by decide) (by decide)).trans hnil)
      ((hs2Mark 7 (by decide) (by decide) (by decide)).trans hone)
      ((hs2Mark 0 (by decide) (by decide) (by decide)).trans hcur)
      (by rw [hh2s]; exact hProw)
      (by rw [hh2s, show s2.reg cand1Reg = s.reg cand1Reg from hs2Mark 2 (by decide) (by decide) (by decide)]; exact hc1)
  have hs3Mark (i : Fin 11) (h5 : i.val ≠ 5) (h9 : i.val ≠ 9) (h10 : i.val ≠ 10) :
      s3.reg (markReg i) = s.reg (markReg i) :=
    (hpres3 i h5 h9 h10).trans (hs2Mark i h5 h9 h10)
  have hh3s : s3.heap = s.heap := hh3.trans hh2s
  have hsz3 : s3.size = s.size := congrArg (fun h => h.keys.card) hh3s
  -- Step 4: testCandRoutine cand2Reg
  obtain ⟨s4, hr4, hh4, hs4Win, hpres4⟩ :=
    testCandRoutine_runs cand2Reg (by simp [cand2Reg, markReg_val]) (by simp [cand2Reg, markReg_val])
      s3 pAddr p c2
      ((hs3Mark 6 (by decide) (by decide) (by decide)).trans hnil)
      ((hs3Mark 7 (by decide) (by decide) (by decide)).trans hone)
      ((hs3Mark 0 (by decide) (by decide) (by decide)).trans hcur)
      (by rw [hh3s]; exact hProw)
      (by rw [hh3s, show s3.reg cand2Reg = s.reg cand2Reg from hs3Mark 3 (by decide) (by decide) (by decide)]; exact hc2)
  have hs4Mark (i : Fin 11) (h5 : i.val ≠ 5) (h9 : i.val ≠ 9) (h10 : i.val ≠ 10) :
      s4.reg (markReg i) = s.reg (markReg i) :=
    (hpres4 i h5 h9 h10).trans (hs3Mark i h5 h9 h10)
  have hh4s : s4.heap = s.heap := hh4.trans hh3s
  have hsz4 : s4.size = s.size := congrArg (fun h => h.keys.card) hh4s
  have hwinVal : s4.reg winnerReg = expectedOwnerWord c0 c1 c2 p := by
    rw [hs4Win, hs3Win, hs2Win, hs1Win, stepOwner_three]
  -- Step 5: write winnerReg to patchCurReg[3]
  have hs4Cur : s4.reg patchCurReg = .ptr pAddr := (hs4Mark 0 (by decide) (by decide) (by decide)).trans hcur
  let h5Heap := s.heap.insert pAddr (Function.update pRow 3 (expectedOwnerWord c0 c1 c2 p))
  let s5 : Store MarkRegs 10 := {s4 with heap := h5Heap}
  have hr5 : (markWrite patchCurReg 3 winnerReg).Runs s4 s5 1 s.size := by
    have hw := markWrite_runs patchCurReg 3 winnerReg s4 pAddr pRow hs4Cur (hh4s.symm ▸ hpLk)
    simpa only [s5, h5Heap, hh4s, hwinVal, hsz4] using hw
  have hsz5 : s5.size = s.size := by
    change h5Heap.keys.card = s.heap.keys.card
    rw [insert_update_keys s.heap hpLk]
  -- Step 6: update centerAliveReg
  have hs5Nil : s5.reg nilReg = .nil := (hs4Mark 6 (by decide) (by decide) (by decide)).trans hnil
  have hs5One : s5.reg oneReg = .scalar 1 := (hs4Mark 7 (by decide) (by decide) (by decide)).trans hone
  have hs5Alive : s5.reg centerAliveReg = .scalar (if alive then 1 else 0) :=
    (hs4Mark 4 (by decide) (by decide) (by decide)).trans halive
  have hs5Cand1 : s5.reg cand1Reg = s.reg cand1Reg := hs4Mark 2 (by decide) (by decide) (by decide)
  have hs5Win : s5.reg winnerReg = expectedOwnerWord c0 c1 c2 p := hwinVal
  let aliveBranch :=
    Routine.branch (.equal cand1Reg nilReg)
      (markCopy centerAliveReg centerAliveReg)
      (Routine.branch (.equal cand1Reg winnerReg)
        (markCopy oneReg centerAliveReg) (markCopy centerAliveReg centerAliveReg))
  have hAliveStep : ∃ s6, aliveBranch.Runs s5 s6 3 s.size ∧ s6.heap = h5Heap ∧
      s6.reg centerAliveReg = .scalar (if nextAlive alive c0 c1 c2 p then 1 else 0) ∧
      ∀ i : Fin 11, i.val ≠ 4 → s6.reg (markReg i) = s5.reg (markReg i) := by
    cases c1 with
    | none =>
      have hc1Nil : s5.reg cand1Reg = .nil := hs5Cand1.trans hc1
      let s6 := s5.put centerAliveReg (s5.reg centerAliveReg)
      have hcp : (markCopy centerAliveReg centerAliveReg).Runs s5 s6 1 s.size := by
        simpa only [hsz5] using markCopy_runs centerAliveReg centerAliveReg s5
      have hbr := branch_eq_true_runs (P := markCopy centerAliveReg centerAliveReg)
        (Q := Routine.branch (.equal cand1Reg winnerReg)
          (markCopy oneReg centerAliveReg) (markCopy centerAliveReg centerAliveReg))
        (hc1Nil.trans hs5Nil.symm) hcp
      refine ⟨s6, hbr.mono (by omega) (by rw [hsz5]; simp), rfl, ?_, ?_⟩
      · simp [s6, put_reg_self, hs5Alive, nextAlive]
      · intro i h4
        exact put_reg_of_ne _ _ (by simp [centerAliveReg, markReg_val]; omega)
    | some x1 =>
      rcases x1 with ⟨c1Addr, c1Sc⟩
      have hc1Ptr : s5.reg cand1Reg = .ptr c1Addr := hs5Cand1.trans hc1.1
      have hne1 : s5.reg cand1Reg ≠ s5.reg nilReg := by rw [hc1Ptr, hs5Nil]; simp
      by_cases hmatch : expectedOwnerWord c0 (some (c1Addr, c1Sc)) c2 p = .ptr c1Addr
      · have heq2 : s5.reg cand1Reg = s5.reg winnerReg := by rw [hc1Ptr, hs5Win, hmatch]
        let s6 := s5.put centerAliveReg (s5.reg oneReg)
        have hcp : (markCopy oneReg centerAliveReg).Runs s5 s6 1 s.size := by
          simpa only [hsz5] using markCopy_runs oneReg centerAliveReg s5
        have hbr2 := branch_eq_true_runs (P := markCopy oneReg centerAliveReg)
          (Q := markCopy centerAliveReg centerAliveReg) heq2 hcp
        have hbr1 := branch_eq_false_runs (P := markCopy centerAliveReg centerAliveReg)
          (Q := Routine.branch (.equal cand1Reg winnerReg)
            (markCopy oneReg centerAliveReg) (markCopy centerAliveReg centerAliveReg))
          hne1 hbr2
        refine ⟨s6, hbr1.mono (by omega) (by rw [hsz5]; simp), rfl, ?_, ?_⟩
        · simp [s6, put_reg_self, hs5One, nextAlive, hmatch]
        · intro i h4
          exact put_reg_of_ne _ _ (by simp [centerAliveReg, markReg_val]; omega)
      · have hne2 : s5.reg cand1Reg ≠ s5.reg winnerReg := by
          rw [hc1Ptr, hs5Win]; exact Ne.symm hmatch
        let s6 := s5.put centerAliveReg (s5.reg centerAliveReg)
        have hcp : (markCopy centerAliveReg centerAliveReg).Runs s5 s6 1 s.size := by
          simpa only [hsz5] using markCopy_runs centerAliveReg centerAliveReg s5
        have hbr2 := branch_eq_false_runs (P := markCopy oneReg centerAliveReg)
          (Q := markCopy centerAliveReg centerAliveReg) hne2 hcp
        have hbr1 := branch_eq_false_runs (P := markCopy centerAliveReg centerAliveReg)
          (Q := Routine.branch (.equal cand1Reg winnerReg)
            (markCopy oneReg centerAliveReg) (markCopy centerAliveReg centerAliveReg))
          hne1 hbr2
        refine ⟨s6, hbr1.mono (by omega) (by rw [hsz5]; simp), rfl, ?_, ?_⟩
        · simp [s6, put_reg_self, hs5Alive, nextAlive, hmatch]
        · intro i h4
          exact put_reg_of_ne _ _ (by simp [centerAliveReg, markReg_val]; omega)
  obtain ⟨s6, hr6, hh6, hs6Alive, hpres6⟩ := hAliveStep
  have hsz6 : s6.size = s.size := by rw [Store.size, hh6]; exact hsz5
  -- Step 7: advance patchCurReg := patchCurReg[4]
  have hs6Cur : s6.reg patchCurReg = .ptr pAddr := (hpres6 0 (by decide)).trans hs4Cur
  have hLk5 : s6.heap.lookup pAddr = some (Function.update pRow 3 (expectedOwnerWord c0 c1 c2 p)) := by
    rw [hh6]; simp [h5Heap, Finmap.lookup_insert]
  let s7 := s6.put patchCurReg (Function.update pRow 3 (expectedOwnerWord c0 c1 c2 p) 4)
  have hr7 : (markRead patchCurReg 4 patchCurReg).Runs s6 s7 1 s.size := by
    simpa only [hsz6] using markRead_runs patchCurReg 4 patchCurReg s6 pAddr _ hs6Cur hLk5
  have hs7Cur : s7.reg patchCurReg = patchNextWord rest := by
    rw [put_reg_self, Function.update_of_ne (by decide), hpNext]
  have hs7Nil : s7.reg nilReg = .nil :=
    (put_reg_of_ne _ _ (by simp [patchCurReg, nilReg, markReg_val])).trans
      ((hpres6 6 (by decide)).trans hs5Nil)
  have hs7One : s7.reg oneReg = .scalar 1 :=
    (put_reg_of_ne _ _ (by simp [patchCurReg, oneReg, markReg_val])).trans
      ((hpres6 7 (by decide)).trans hs5One)
  have hsz7 : s7.size = s.size := hsz6
  -- Step 8: set tmpReg := (patchCurReg == nilReg ? oneReg : nilReg)
  let tmpBranch :=
    Routine.branch (.equal patchCurReg nilReg) (markCopy oneReg tmpReg) (markCopy nilReg tmpReg)
  have hTmpStep : ∃ t, tmpBranch.Runs s7 t 2 s.size ∧ t.heap = h5Heap ∧
      t.reg tmpReg = (if rest.isEmpty then .scalar 1 else .nil) ∧
      ∀ i : Fin 11, i.val ≠ 8 → t.reg (markReg i) = s7.reg (markReg i) := by
    cases rest with
    | nil =>
      have heq : s7.reg patchCurReg = s7.reg nilReg := by rw [hs7Cur, patchNextWord, hs7Nil]
      let t := s7.put tmpReg (s7.reg oneReg)
      have hcp : (markCopy oneReg tmpReg).Runs s7 t 1 s.size := by
        simpa only [hsz7] using markCopy_runs oneReg tmpReg s7
      have hbr := branch_eq_true_runs (P := markCopy oneReg tmpReg) (Q := markCopy nilReg tmpReg)
        heq hcp
      refine ⟨t, by simpa only [hsz7, max_self] using hbr, hh6, ?_, ?_⟩
      · simp [t, put_reg_self, hs7One]
      · intro i h8
        exact put_reg_of_ne _ _ (by simp [tmpReg, markReg_val]; omega)
    | cons nxt rest' =>
      have hne : s7.reg patchCurReg ≠ s7.reg nilReg := by rw [hs7Cur, patchNextWord, hs7Nil]; simp
      let t := s7.put tmpReg (s7.reg nilReg)
      have hcp : (markCopy nilReg tmpReg).Runs s7 t 1 s.size := by
        simpa only [hsz7] using markCopy_runs nilReg tmpReg s7
      have hbr := branch_eq_false_runs (P := markCopy oneReg tmpReg) (Q := markCopy nilReg tmpReg)
        hne hcp
      refine ⟨t, by simpa only [hsz7, max_self] using hbr, hh6, ?_, ?_⟩
      · simp [t, put_reg_self, hs7Nil]
      · intro i h8
        exact put_reg_of_ne _ _ (by simp [tmpReg, markReg_val]; omega)
  obtain ⟨t, hr8, hht, htTmp, hpres8⟩ := hTmpStep
  have hall :=
    Routine.seq_runs patchCurReg hr1
    (Routine.seq_runs patchCurReg (by simpa only [show s1.size = s.size from rfl] using hr2)
    (Routine.seq_runs patchCurReg (by simpa only [hsz2] using hr3)
    (Routine.seq_runs patchCurReg (by simpa only [hsz3] using hr4)
    (Routine.seq_runs patchCurReg hr5
    (Routine.seq_runs patchCurReg hr6
    (Routine.seq_runs patchCurReg hr7 hr8))))))
  have htMark (i : Fin 11) (h0 : i.val ≠ 0) (h4 : i.val ≠ 4) (h5 : i.val ≠ 5) (h8 : i.val ≠ 8)
      (h9 : i.val ≠ 9) (h10 : i.val ≠ 10) : t.reg (markReg i) = s.reg (markReg i) := by
    rw [hpres8 i h8]
    rw [put_reg_of_ne _ _ (by simp [patchCurReg, markReg_val]; omega)]
    rw [hpres6 i h4]
    exact hs4Mark i h5 h9 h10
  have htC0 : t.reg cand0Reg = s.reg cand0Reg :=
    htMark 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have htC1 : t.reg cand1Reg = s.reg cand1Reg :=
    htMark 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have htC2 : t.reg cand2Reg = s.reg cand2Reg :=
    htMark 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨t, hall.mono (by dsimp [markStepClock]; omega) (by simp), ?_, ?_, ?_, htTmp, ?_,
    htC0, htC1, htC2,
    (htMark 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hnil,
    (htMark 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hone,
    ?_, ?_, ?_, ?_⟩
  · rw [hht, hpLk]
  · rw [Store.size, hht]; exact hsz5
  · exact (hpres8 0 (by decide)).trans hs7Cur
  · exact (hpres8 4 (by decide)).trans
      ((put_reg_of_ne _ _ (by simp [patchCurReg, markReg_val])).trans hs6Alive)
  · rw [hht]
    exact patchListRows_of_update_field hpLk (Or.inl rfl) _ (hpNext ▸ hRestPatch)
  · rw [hht, htC0]
    exact candStored_of_update_field3 hpLk _ hc0
  · rw [hht, htC1]
    exact candStored_of_update_field3 hpLk _ hc1
  · rw [hht, htC2]
    exact candStored_of_update_field3 hpLk _ hc2

private theorem markLoop_runs (patch : List (ℕ × TaggedPoint))
    (c0 c1 c2 : Option (ℕ × SymShortcut)) (alive : Bool) (s : Store MarkRegs 10)
    (hcur : s.reg patchCurReg = patchNextWord patch)
    (htmp : s.reg tmpReg = (if patch.isEmpty then .scalar 1 else .nil))
    (hnil : s.reg nilReg = .nil) (hone : s.reg oneReg = .scalar 1)
    (halive : s.reg centerAliveReg = .scalar (if alive then 1 else 0))
    (hc0 : CandStored s.heap (s.reg cand0Reg) c0)
    (hc1 : CandStored s.heap (s.reg cand1Reg) c1)
    (hc2 : CandStored s.heap (s.reg cand2Reg) c2)
    (hPatch : PatchListRows s.heap (patchNextWord patch) patch) :
    ∃ t, (Routine.repeatWhile (.equal tmpReg nilReg) patchCurReg markStepRoutine).Runs s t
        (patch.length * (markStepClock + 2) + 1) s.size ∧
      t.heap = patchMarkedHeap c0 c1 c2 s.heap patch ∧
      t.size = s.size ∧
      t.reg patchCurReg = .nil ∧
      t.reg nilReg = .nil ∧
      t.reg oneReg = .scalar 1 ∧
      t.reg centerAliveReg = .scalar (if alive || centerSurvived c0 c1 c2 patch then 1 else 0) ∧
      t.reg cand0Reg = s.reg cand0Reg ∧
      t.reg cand1Reg = s.reg cand1Reg ∧
      t.reg cand2Reg = s.reg cand2Reg := by
  induction patch generalizing s alive with
  | nil =>
    have hdone : (Comparison.equal tmpReg nilReg).target s = some false := by
      simp [Comparison.target, htmp, hnil]
    refine ⟨s, by simpa using Routine.while_done (reg := patchCurReg) (body := markStepRoutine) hdone,
      rfl, rfl, hcur, hnil, hone, ?_, rfl, rfl, rfl⟩
    cases c1 <;> simp [halive, centerSurvived]
  | cons x rest ih =>
    rcases x with ⟨pAddr, p⟩
    have hgo : (Comparison.equal tmpReg nilReg).target s = some true := by
      simp [Comparison.target, htmp, hnil]
    obtain ⟨u, hstep, huHeap, huSize, huCur, huTmp, huAlive, huC0, huC1, huC2,
      huNil, huOne, huPatch, huCS0, huCS1, huCS2⟩ :=
      markStepRoutine_runs s pAddr p rest c0 c1 c2 alive hcur hnil hone halive hc0 hc1 hc2 hPatch
    obtain ⟨t, hloop, htHeap, htSize, htCur, htNil, htOne, htAlive, htC0, htC1, htC2⟩ :=
      ih (nextAlive alive c0 c1 c2 p) u huCur huTmp huNil huOne huAlive huCS0 huCS1 huCS2 huPatch
    have hrun := Routine.while_step hgo hstep hloop
    have htime : markStepClock + 2 + (rest.length * (markStepClock + 2) + 1) =
        (rest.length + 1) * (markStepClock + 2) + 1 := by ring
    have hpeak : max (max s.size s.size) (max u.size u.size) = s.size := by
      rw [huSize]; simp
    have hfold : patchMarkedHeap c0 c1 c2 s.heap ((pAddr, p) :: rest) =
        patchMarkedHeap c0 c1 c2 u.heap rest := by
      simp only [patchMarkedHeap, List.foldl_cons, huHeap]
    have haliveEq : (nextAlive alive c0 c1 c2 p || centerSurvived c0 c1 c2 rest) =
        (alive || centerSurvived c0 c1 c2 ((pAddr, p) :: rest)) := by
      cases c1 with
      | none => simp [nextAlive, centerSurvived]
      | some y =>
        rcases y with ⟨addr, sc⟩
        simp [nextAlive, centerSurvived, Bool.or_assoc]
    refine ⟨t, ?_, htHeap.trans hfold.symm, htSize.trans huSize, htCur, htNil, htOne,
      by rw [htAlive, haliveEq], htC0.trans huC0, htC1.trans huC1, htC2.trans huC2⟩
    simpa only [List.length_cons, htime, hpeak] using hrun

theorem markPatchRoutine_runs (s : Store MarkRegs 10)
    (patch : List (ℕ × TaggedPoint)) (c0 c1 c2 : Option (ℕ × SymShortcut))
    (hcur : s.reg patchCurReg = patchNextWord patch)
    (hc0 : CandStored s.heap (s.reg cand0Reg) c0)
    (hc1 : CandStored s.heap (s.reg cand1Reg) c1)
    (hc2 : CandStored s.heap (s.reg cand2Reg) c2)
    (hPatch : PatchListRows s.heap (patchNextWord patch) patch) :
    ∃ t, markPatchRoutine.Runs s t
        (markInitClock + (patch.length * (markStepClock + 2) + 1)) s.size ∧
      t.heap = patchMarkedHeap c0 c1 c2 s.heap patch ∧
      t.size = s.size ∧
      t.reg patchCurReg = .nil ∧
      t.reg nilReg = .nil ∧
      t.reg oneReg = .scalar 1 ∧
      t.reg centerAliveReg = .scalar (if centerSurvived c0 c1 c2 patch then 1 else 0) ∧
      t.reg cand0Reg = s.reg cand0Reg ∧
      t.reg cand1Reg = s.reg cand1Reg ∧
      t.reg cand2Reg = s.reg cand2Reg := by
  -- Init step 1: clear nilReg
  let s1 := s.put nilReg .nil
  have hr1 : (markAtom (.assignment (.clear nilReg))).Runs s s1 1 s.size :=
    markAtom_runs (by simp [Atom.exec, Assignment.eval, s1])
  -- Init step 2: const 1 oneReg
  let s2 := s1.put oneReg (.scalar 1)
  have hr2 : (markConst 1 oneReg).Runs s1 s2 1 s.size := markConst_runs 1 oneReg s1
  -- Init step 3: const 0 centerAliveReg
  let s3 := s2.put centerAliveReg (.scalar 0)
  have hr3 : (markConst 0 centerAliveReg).Runs s2 s3 1 s.size := markConst_runs 0 centerAliveReg s2
  have hs3Cur : s3.reg patchCurReg = patchNextWord patch := by
    rw [put_reg_of_ne _ _ (by simp [patchCurReg, centerAliveReg, markReg_val]),
        put_reg_of_ne _ _ (by simp [patchCurReg, oneReg, markReg_val]),
        put_reg_of_ne _ _ (by simp [patchCurReg, nilReg, markReg_val]), hcur]
  have hs3Nil : s3.reg nilReg = .nil := by
    rw [put_reg_of_ne _ _ (by simp [nilReg, centerAliveReg, markReg_val]),
        put_reg_of_ne _ _ (by simp [nilReg, oneReg, markReg_val]), put_reg_self]
  have hs3One : s3.reg oneReg = .scalar 1 := by
    rw [put_reg_of_ne _ _ (by simp [oneReg, centerAliveReg, markReg_val]), put_reg_self]
  have hs3Alive : s3.reg centerAliveReg = .scalar (if false then 1 else 0) := by
    simp [s3, put_reg_self]
  have hs3Cand (i : Fin 11) (h1 : i.val ≤ 3) : s3.reg (markReg i) = s.reg (markReg i) := by
    rw [put_reg_of_ne _ _ (by simp [centerAliveReg, markReg_val]; omega),
        put_reg_of_ne _ _ (by simp [oneReg, markReg_val]; omega),
        put_reg_of_ne _ _ (by simp [nilReg, markReg_val]; omega)]
  -- Init step 4: branch on patchCurReg == nilReg
  let initBranch :=
    Routine.branch (.equal patchCurReg nilReg) (markCopy oneReg tmpReg) (markCopy nilReg tmpReg)
  have hInitBr : ∃ s4, initBranch.Runs s3 s4 2 s.size ∧ s4.heap = s.heap ∧
      s4.reg tmpReg = (if patch.isEmpty then .scalar 1 else .nil) ∧
      ∀ i : Fin 11, i.val ≠ 8 → s4.reg (markReg i) = s3.reg (markReg i) := by
    cases patch with
    | nil =>
      have heq : s3.reg patchCurReg = s3.reg nilReg := by rw [hs3Cur, patchNextWord, hs3Nil]
      let s4 := s3.put tmpReg (s3.reg oneReg)
      have hbr := branch_eq_true_runs (P := markCopy oneReg tmpReg) (Q := markCopy nilReg tmpReg)
        heq (markCopy_runs oneReg tmpReg s3)
      refine ⟨s4, by simpa only [show s3.size = s.size from rfl, max_self] using hbr, rfl, ?_, ?_⟩
      · simp [s4, put_reg_self, hs3One]
      · intro i h8
        exact put_reg_of_ne _ _ (by simp [tmpReg, markReg_val]; omega)
    | cons x xs =>
      have hne : s3.reg patchCurReg ≠ s3.reg nilReg := by rw [hs3Cur, patchNextWord, hs3Nil]; simp
      let s4 := s3.put tmpReg (s3.reg nilReg)
      have hbr := branch_eq_false_runs (P := markCopy oneReg tmpReg) (Q := markCopy nilReg tmpReg)
        hne (markCopy_runs nilReg tmpReg s3)
      refine ⟨s4, by simpa only [show s3.size = s.size from rfl, max_self] using hbr, rfl, ?_, ?_⟩
      · simp [s4, put_reg_self, hs3Nil]
      · intro i h8
        exact put_reg_of_ne _ _ (by simp [tmpReg, markReg_val]; omega)
  obtain ⟨s4, hr4, hh4, hs4Tmp, hpres4⟩ := hInitBr
  have hs4C0 : s4.reg cand0Reg = s.reg cand0Reg := (hpres4 1 (by decide)).trans (hs3Cand 1 (by decide))
  have hs4C1 : s4.reg cand1Reg = s.reg cand1Reg := (hpres4 2 (by decide)).trans (hs3Cand 2 (by decide))
  have hs4C2 : s4.reg cand2Reg = s.reg cand2Reg := (hpres4 3 (by decide)).trans (hs3Cand 3 (by decide))
  obtain ⟨t, hr5, htHeap, htSize, htCur, htNil, htOne, htAlive, htC0, htC1, htC2⟩ :=
    markLoop_runs patch c0 c1 c2 false s4
      ((hpres4 0 (by decide)).trans hs3Cur)
      hs4Tmp
      ((hpres4 6 (by decide)).trans hs3Nil)
      ((hpres4 7 (by decide)).trans hs3One)
      ((hpres4 4 (by decide)).trans hs3Alive)
      (by simpa only [hh4, hs4C0] using hc0)
      (by simpa only [hh4, hs4C1] using hc1)
      (by simpa only [hh4, hs4C2] using hc2)
      (by simpa only [hh4] using hPatch)
  have hsz4 : s4.size = s.size := congrArg (fun h => h.keys.card) hh4
  have hall :=
    Routine.seq_runs patchCurReg hr1
    (Routine.seq_runs patchCurReg hr2
    (Routine.seq_runs patchCurReg hr3
    (Routine.seq_runs patchCurReg hr4 (by simpa only [hsz4] using hr5))))
  refine ⟨t, ?_, by simpa only [hh4] using htHeap, htSize.trans hsz4, htCur, htNil, htOne,
    by simpa using htAlive, htC0.trans hs4C0, htC1.trans hs4C1, htC2.trans hs4C2⟩
  exact hall.mono (by dsimp [markInitClock]; omega) (by simp)

/-! ### Heap-preservation lemmas for Stage 1 (`patchMarkedHeap`) -/

theorem patchMarkedHeap_keys (c0 c1 c2 : Option (ℕ × SymShortcut))
    (h : HeapFrame.Rows 10) (patch : List (ℕ × TaggedPoint)) :
    (patchMarkedHeap c0 c1 c2 h patch).keys = h.keys := by
  induction patch generalizing h with
  | nil => rfl
  | cons x rest ih =>
    simp only [patchMarkedHeap, List.foldl_cons]
    cases hlk : h.lookup x.1 with
    | none => exact ih h
    | some row =>
      exact (ih _).trans (insert_update_keys h hlk _)

theorem patchMarkedHeap_lookup_not_mem (c0 c1 c2 : Option (ℕ × SymShortcut))
    (h : HeapFrame.Rows 10) (patch : List (ℕ × TaggedPoint)) {a : ℕ}
    (hnot : a ∉ patch.map Prod.fst) :
    (patchMarkedHeap c0 c1 c2 h patch).lookup a = h.lookup a := by
  induction patch generalizing h with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [patchMarkedHeap, List.foldl_cons]
    cases hlk : h.lookup x.1 with
    | none => exact ih h hnot.2
    | some row =>
      change (patchMarkedHeap c0 c1 c2 (h.insert x.1 (Function.update row 3 (expectedOwnerWord c0 c1 c2 x.2))) rest).lookup a = h.lookup a
      rw [ih _ hnot.2, Finmap.lookup_insert_of_ne _ hnot.1]

theorem patchMarkedHeap_lookup_mem (c0 c1 c2 : Option (ℕ × SymShortcut))
    (h : HeapFrame.Rows 10) (patch : List (ℕ × TaggedPoint))
    (hnd : (patch.map Prod.fst).Nodup) {a : ℕ} {p : TaggedPoint} {row : Fin 10 → Word}
    (hmem : (a, p) ∈ patch) (hlk : h.lookup a = some row) :
    (patchMarkedHeap c0 c1 c2 h patch).lookup a =
      some (Function.update row 3 (expectedOwnerWord c0 c1 c2 p)) := by
  induction patch generalizing h with
  | nil => cases hmem
  | cons x rest ih =>
    rcases x with ⟨b, q⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [patchMarkedHeap, List.foldl_cons]
    rcases List.mem_cons.mp hmem with hEq | hRest
    · rcases hEq with ⟨rfl, rfl⟩
      rw [hlk]
      change (patchMarkedHeap c0 c1 c2 (h.insert a (Function.update row 3 (expectedOwnerWord c0 c1 c2 p))) rest).lookup a = _
      rw [patchMarkedHeap_lookup_not_mem c0 c1 c2 _ rest hnd.1, Finmap.lookup_insert]
    · have hne : a ≠ b := fun e => hnd.1 (e ▸ List.mem_map.mpr ⟨(a, p), hRest, rfl⟩)
      cases hlkB : h.lookup b with
      | none => exact ih h hnd.2 hRest hlk
      | some rowB =>
        exact ih _ hnd.2 hRest (by rw [Finmap.lookup_insert_of_ne _ hne, hlk])

theorem patchMarkedHeap_preserves_field (c0 c1 c2 : Option (ℕ × SymShortcut))
    (h : HeapFrame.Rows 10) (patch : List (ℕ × TaggedPoint)) {a : ℕ} {row : Fin 10 → Word}
    (hlk : h.lookup a = some row) :
    ∃ row', (patchMarkedHeap c0 c1 c2 h patch).lookup a = some row' ∧
      ∀ f : Fin 10, f ≠ 3 → row' f = row f := by
  induction patch generalizing h row with
  | nil => exact ⟨row, hlk, fun _ _ => rfl⟩
  | cons x rest ih =>
    simp only [patchMarkedHeap, List.foldl_cons]
    cases hlkX : h.lookup x.1 with
    | none => exact ih h hlk
    | some rowX =>
      obtain ⟨row1, hlk1, hpres1⟩ := insert_update_field_preserves hlkX 3 _ hlk
      obtain ⟨row2, hlk2, hpres2⟩ := ih _ hlk1
      exact ⟨row2, hlk2, fun f hf => (hpres2 f hf).trans (hpres1 f hf)⟩

theorem patchMarkedHeap_patchListRows (c0 c1 c2 : Option (ℕ × SymShortcut))
    (h : HeapFrame.Rows 10) (patch xs : List (ℕ × TaggedPoint)) {w : Word}
    (hp : PatchListRows h w xs) :
    PatchListRows (patchMarkedHeap c0 c1 c2 h patch) w xs := by
  induction patch generalizing h with
  | nil => exact hp
  | cons x rest ih =>
    simp only [patchMarkedHeap, List.foldl_cons]
    cases hlk : h.lookup x.1 with
    | none => exact ih h hp
    | some row =>
      exact ih _ (patchListRows_of_update_field hlk (Or.inl rfl) _ hp)

theorem patchMarkedHeap_ownershipRows (c0 c1 c2 : Option (ℕ × SymShortcut))
    (h : HeapFrame.Rows 10) (patch : List (ℕ × TaggedPoint)) (rows : List ℕ)
    (hown : DCH.Unified.Merger.SymbolicClip.OwnershipRows h rows) :
    DCH.Unified.Merger.SymbolicClip.OwnershipRows (patchMarkedHeap c0 c1 c2 h patch) rows := by
  induction rows with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨⟨row, hlk, h9⟩, hrest⟩ := hown
    obtain ⟨row', hlk', hpres⟩ := patchMarkedHeap_preserves_field c0 c1 c2 h patch hlk
    refine ⟨⟨row', hlk', ?_⟩, ih hrest⟩
    rw [hpres (DCH.PointerMachine.Arena.after 8) (by decide), h9]

/-! ### Stage 2: Center shortcut retirement (`retireCenterRoutine`) -/

def retireCenterHeap (c1 : Option (ℕ × SymShortcut)) (alive : Bool)
    (h : HeapFrame.Rows 10) : HeapFrame.Rows 10 :=
  match c1 with
  | none => h
  | some (addr, _) => if alive then h else h.erase addr

def retireCenterAddr (c1 : Option (ℕ × SymShortcut)) (alive : Bool) : Option ℕ :=
  match c1 with
  | none => none
  | some (addr, _) => if alive then none else some addr

def retireCenterClock : ℕ := 5

/-- Stage 2 physical routine: if `centerAliveReg = 0` and `cand1Reg ≠ .nil`,
physically `.release` the center shortcut record; otherwise no-op. -/
def retireCenterRoutine : Routine MarkRegs 10 :=
  Routine.seq patchCurReg (markConst 0 tmpReg)
    (Routine.branch (.equal centerAliveReg tmpReg)
      (Routine.branch (.equal cand1Reg nilReg)
        (Routine.skip MarkRegs 10)
        (DCH.Unified.Barrier.freeReg cand1Reg))
      (Routine.skip MarkRegs 10))

theorem retireCenterHeap_keys (c1 : Option (ℕ × SymShortcut)) (alive : Bool)
    (h : HeapFrame.Rows 10) :
    (retireCenterHeap c1 alive h).keys =
      h.keys \ (retireCenterAddr c1 alive).toList.toFinset := by
  cases c1 with
  | none => simp [retireCenterHeap, retireCenterAddr]
  | some x =>
    cases alive <;> simp [retireCenterHeap, retireCenterAddr, Finmap.keys_erase]
    ext a; simp [and_comm]

theorem retireCenterHeap_size_le (c1 : Option (ℕ × SymShortcut)) (alive : Bool)
    (h : HeapFrame.Rows 10) :
    (retireCenterHeap c1 alive h).keys.card ≤ h.keys.card := by
  cases c1 with
  | none => simp [retireCenterHeap]
  | some x =>
    cases alive with
    | true => simp [retireCenterHeap]
    | false =>
      simp only [retireCenterHeap, Bool.false_eq_true, ↓reduceIte, Finmap.keys_erase]
      exact Finset.card_erase_le

theorem retireCenterHeap_patchListRows (c1 : Option (ℕ × SymShortcut)) (alive : Bool)
    {h : HeapFrame.Rows 10} {w : Word} {xs : List (ℕ × TaggedPoint)}
    (hp : PatchListRows h w xs)
    (hdisj : ∀ addr, retireCenterAddr c1 alive = some addr → addr ∉ xs.map Prod.fst) :
    PatchListRows (retireCenterHeap c1 alive h) w xs := by
  cases c1 with
  | none => exact hp
  | some x =>
    cases alive with
    | true => exact hp
    | false =>
      rcases x with ⟨cAddr, sc⟩
      have hnot : cAddr ∉ xs.map Prod.fst := hdisj cAddr rfl
      clear hdisj
      change PatchListRows (h.erase cAddr) w xs
      induction xs generalizing w with
      | nil =>
        cases w with
        | nil => trivial
        | ptr _ | scalar _ => exact False.elim hp
      | cons y ys ih =>
        cases w with
        | nil | scalar _ => exact False.elim hp
        | ptr a =>
          obtain ⟨rfl, row, hlk, h0, h1, h2, h4, hrest, hnd⟩ := hp
          simp only [List.map_cons, List.mem_cons, not_or] at hnot
          have hne : y.1 ≠ cAddr := Ne.symm hnot.1
          exact ⟨rfl, row, (Finmap.lookup_erase_ne hne).trans hlk, h0, h1, h2, h4,
            ih hrest hnot.2, hnd⟩

theorem retireCenterHeap_ownershipRows (c1 : Option (ℕ × SymShortcut)) (alive : Bool)
    {h : HeapFrame.Rows 10} {rows : List ℕ}
    (hown : DCH.Unified.Merger.SymbolicClip.OwnershipRows h rows)
    (hdisj : ∀ addr, retireCenterAddr c1 alive = some addr → addr ∉ rows) :
    DCH.Unified.Merger.SymbolicClip.OwnershipRows (retireCenterHeap c1 alive h) rows := by
  cases c1 with
  | none => exact hown
  | some x =>
    cases alive with
    | true => exact hown
    | false =>
      exact DCH.PointerMachine.Arena.SpineAt.erase hown (hdisj x.1 rfl)

theorem retireCenterRoutine_runs (s : Store MarkRegs 10)
    (c1 : Option (ℕ × SymShortcut)) (alive : Bool)
    (hAlive : s.reg centerAliveReg = .scalar (if alive then 1 else 0))
    (hNil : s.reg nilReg = .nil)
    (hCand1 : match c1 with
      | none => s.reg cand1Reg = .nil
      | some (addr, _) => s.reg cand1Reg = .ptr addr ∧ addr ∈ s.heap) :
    ∃ t, retireCenterRoutine.Runs s t retireCenterClock s.size ∧
      t.heap = retireCenterHeap c1 alive s.heap ∧
      t.heap.keys = s.heap.keys \ (retireCenterAddr c1 alive).toList.toFinset ∧
      (∀ addr sc, c1 = some (addr, sc) → alive = false →
        t.heap = s.heap.erase addr ∧ t.size + 1 = s.size ∧
        ∀ i, i ≠ addr → t.heap.lookup i = s.heap.lookup i) ∧
      (∀ r : Fin MarkRegs, r ≠ tmpReg → t.reg r = s.reg r) := by
  let s1 := s.put tmpReg (.scalar 0)
  have hr1 : (markConst 0 tmpReg).Runs s s1 1 s.size := markConst_runs 0 tmpReg s
  have hne_of (r : Fin MarkRegs) (hne : r ≠ tmpReg) : s1.reg r = s.reg r :=
    put_reg_of_ne s (.scalar 0) (fun e => hne (Fin.ext e))
  have hs1Tmp : s1.reg tmpReg = .scalar 0 := put_reg_self s tmpReg (.scalar 0)
  have hs1Alive : s1.reg centerAliveReg = .scalar (if alive then 1 else 0) :=
    (hne_of centerAliveReg (by intro e; have := congrArg Fin.val e; simp [centerAliveReg, tmpReg, markReg_val] at this)).trans hAlive
  have hs1Nil : s1.reg nilReg = .nil :=
    (hne_of nilReg (by intro e; have := congrArg Fin.val e; simp [nilReg, tmpReg, markReg_val] at this)).trans hNil
  have hs1Cand1 : s1.reg cand1Reg = s.reg cand1Reg :=
    hne_of cand1Reg (by intro e; have := congrArg Fin.val e; simp [cand1Reg, tmpReg, markReg_val] at this)
  cases alive with
  | true =>
    have hne : s1.reg centerAliveReg ≠ s1.reg tmpReg := by
      rw [hs1Alive, hs1Tmp]; simp
    have hbr := branch_eq_false_runs
      (P := Routine.branch (.equal cand1Reg nilReg)
        (Routine.skip MarkRegs 10) (DCH.Unified.Barrier.freeReg cand1Reg))
      (Q := Routine.skip MarkRegs 10)
      hne (Routine.skip_runs s1)
    have hall := Routine.seq_runs patchCurReg hr1 hbr
    refine ⟨s1, hall.mono (by dsimp [retireCenterClock]; omega) (by simp [s1, Store.size, Store.put]), ?_, ?_, ?_, ?_⟩
    · cases c1 <;> rfl
    · cases c1 <;> simp [retireCenterAddr, s1, Store.put]
    · intro _ _ _ h; cases h
    · exact hne_of
  | false =>
    have heq : s1.reg centerAliveReg = s1.reg tmpReg := by
      rw [hs1Alive, hs1Tmp]; simp
    cases c1 with
    | none =>
      have hcNil : s1.reg cand1Reg = s1.reg nilReg := by rw [hs1Cand1, hCand1, hs1Nil]
      have hbr2 := branch_eq_true_runs
        (P := Routine.skip MarkRegs 10) (Q := DCH.Unified.Barrier.freeReg cand1Reg)
        hcNil (Routine.skip_runs s1)
      have hbr1 := branch_eq_true_runs
        (P := Routine.branch (.equal cand1Reg nilReg)
          (Routine.skip MarkRegs 10) (DCH.Unified.Barrier.freeReg cand1Reg))
        (Q := Routine.skip MarkRegs 10) heq hbr2
      have hall := Routine.seq_runs patchCurReg hr1 hbr1
      refine ⟨s1, hall.mono (by dsimp [retireCenterClock]; omega) (by simp [s1, Store.size, Store.put]), rfl, ?_, ?_, hne_of⟩
      · simp [retireCenterAddr, s1, Store.put]
      · intro _ _ h; cases h
    | some x =>
      rcases x with ⟨cAddr, sc⟩
      obtain ⟨hPtr, hLive⟩ := hCand1
      have hcPtr : s1.reg cand1Reg = .ptr cAddr := hs1Cand1.trans hPtr
      have hcNe : s1.reg cand1Reg ≠ s1.reg nilReg := by rw [hcPtr, hs1Nil]; simp
      let t : Store MarkRegs 10 := ⟨s1.reg, s1.heap.erase cAddr⟩
      have hfree : (DCH.Unified.Barrier.freeReg cand1Reg).Runs s1 t 1 s1.size :=
        DCH.Unified.Barrier.freeReg_runs s1 cand1Reg hcPtr hLive
      have hbr2 := branch_eq_false_runs
        (P := Routine.skip MarkRegs 10) (Q := DCH.Unified.Barrier.freeReg cand1Reg)
        hcNe hfree
      have hbr1 := branch_eq_true_runs
        (P := Routine.branch (.equal cand1Reg nilReg)
          (Routine.skip MarkRegs 10) (DCH.Unified.Barrier.freeReg cand1Reg))
        (Q := Routine.skip MarkRegs 10) heq hbr2
      have hall := Routine.seq_runs patchCurReg hr1 hbr1
      refine ⟨t, hall.mono (by dsimp [retireCenterClock]; omega) (by simp [s1, Store.size, Store.put]), rfl, ?_, ?_, ?_⟩
      · change (s.heap.erase cAddr).keys = _
        simpa [retireCenterHeap] using retireCenterHeap_keys (some (cAddr, sc)) false s.heap
      · intro addr' sc' hEq _
        rcases Option.some.inj hEq with ⟨rfl, rfl⟩
        refine ⟨rfl, ?_, ?_⟩
        · have hmem : cAddr ∈ s.heap.keys := Finmap.mem_keys.mpr hLive
          change (s.heap.erase cAddr).keys.card + 1 = s.heap.keys.card
          rw [Finmap.keys_erase, Finset.card_erase_add_one hmem]
        · intro i hi
          exact Finmap.lookup_erase_ne hi
      · exact hne_of

/-! ### Stage 3: Roof clipping, pointer updates, and old-roof reclamation (`clipRoofRoutine`) -/

/-- Linked list of physical `RoofRecord` rows threaded by fields `4` (`nextRoof`)
and `9` (`nextOwned`, matching `SymbolicClip.OwnershipRows`). -/
def RoofListRows (h : HeapFrame.Rows 10) : Word → List (ℕ × RoofRecord) → Prop
  | .nil, [] => True
  | .ptr a, (a', r) :: rest =>
      a = a' ∧
      ∃ row, h.lookup a = some row ∧
        row 0 = .scalar r.kind ∧
        row 4 = (rest.head?.map (fun x => Word.ptr x.1)).getD .nil ∧
        row 9 = DCH.PointerMachine.Arena.front (rest.map Prod.fst) .nil ∧
        RoofListRows h (row 4) rest ∧
        (a' :: rest.map Prod.fst).Nodup
  | _, _ => False

theorem RoofListRows.toOwnershipRows {h : HeapFrame.Rows 10} {w : Word}
    {rows : List (ℕ × RoofRecord)} (hr : RoofListRows h w rows) :
    DCH.Unified.Merger.SymbolicClip.OwnershipRows h (rows.map Prod.fst) := by
  induction rows generalizing w with
  | nil => trivial
  | cons x rest ih =>
    cases w with
    | nil | scalar _ => exact False.elim hr
    | ptr a =>
      obtain ⟨rfl, row, hlk, _, _, h9, hrest, _⟩ := hr
      exact ⟨⟨row, hlk, h9⟩, ih hrest⟩

def roofKindWord (owner : Word) : Word :=
  if owner = .nil then .scalar 0 else .scalar 1

def edgeCross1Word (vOwner wOwner : Word) : Word :=
  if vOwner = .nil then wOwner
  else if wOwner = .nil then vOwner
  else if vOwner = wOwner then .nil
  else vOwner

def edgeCross2Word (vOwner wOwner : Word) : Word :=
  if vOwner = .nil then .nil
  else if wOwner = .nil then .nil
  else if vOwner = wOwner then .nil
  else wOwner

def updatePatchRoofRow (row : Fin 10 → Word) (nextOwner? : Option Word) : Fin 10 → Word :=
  let vOwner := row 3
  let c1 := match nextOwner? with
    | none => .nil
    | some wOwner => edgeCross1Word vOwner wOwner
  let c2 := match nextOwner? with
    | none => .nil
    | some wOwner => edgeCross2Word vOwner wOwner
  Function.update (Function.update (Function.update row 5 (roofKindWord vOwner)) 6 c1) 7 c2

def clipPatchListHeap (h : HeapFrame.Rows 10) : List (ℕ × TaggedPoint) → HeapFrame.Rows 10
  | [] => h
  | [(a, _)] =>
      match h.lookup a with
      | none => h
      | some row => h.insert a (updatePatchRoofRow row none)
  | (a, _) :: (b, q) :: rest =>
      let h1 := match h.lookup a, h.lookup b with
        | some row, some nextRow => h.insert a (updatePatchRoofRow row (some (nextRow 3)))
        | _, _ => h
      clipPatchListHeap h1 ((b, q) :: rest)

def patchLastWord : List (ℕ × TaggedPoint) → Word
  | [] => .nil
  | [(a, _)] => .ptr a
  | _ :: xs => patchLastWord xs

def updateRoofHeaderHeap (hdr : Option ℕ) (patch : List (ℕ × TaggedPoint))
    (h : HeapFrame.Rows 10) : HeapFrame.Rows 10 :=
  match hdr with
  | none => h
  | some hdrAddr =>
      match h.lookup hdrAddr with
      | none => h
      | some row =>
          h.insert hdrAddr
            (Function.update (Function.update row 4 (patchNextWord patch)) 5 (patchLastWord patch))

def clipRoofHeap (oldRoofRows : List ℕ) (hdr : Option ℕ) (patch : List (ℕ × TaggedPoint))
    (h : HeapFrame.Rows 10) : HeapFrame.Rows 10 :=
  updateRoofHeaderHeap hdr patch (clipPatchListHeap (DCH.PointerMachine.Arena.clearedRows h oldRoofRows) patch)

abbrev ClipRegs : ℕ := 10 + 4

def clipPatchHeadReg : Fin ClipRegs := DCH.PointerMachine.Arena.port (R := 10) 0
def clipCurReg : Fin ClipRegs := DCH.PointerMachine.Arena.port (R := 10) 1
def clipNextReg : Fin ClipRegs := DCH.PointerMachine.Arena.port (R := 10) 2
def clipOwnerReg : Fin ClipRegs := DCH.PointerMachine.Arena.port (R := 10) 3
def clipNextOwnerReg : Fin ClipRegs := DCH.PointerMachine.Arena.port (R := 10) 4
def clipTailReg : Fin ClipRegs := DCH.PointerMachine.Arena.port (R := 10) 5
def clipRoofHdrReg : Fin ClipRegs := DCH.PointerMachine.Arena.port (R := 10) 6
def clipZeroReg : Fin ClipRegs := DCH.PointerMachine.Arena.port (R := 10) 7
def clipOneReg : Fin ClipRegs := DCH.PointerMachine.Arena.port (R := 10) 8
def clipTmpReg : Fin ClipRegs := DCH.PointerMachine.Arena.port (R := 10) 9
def clipOldRoofReg : Fin ClipRegs := DCH.PointerMachine.Arena.head 10
def clipNilReg : Fin ClipRegs := DCH.PointerMachine.Arena.null 10

open DCH.Merger.Physical.BridgeCode (Script)

def clipWritePair (c1Reg c2Reg : Fin ClipRegs) : Script ClipRegs 10 :=
  .seq (.atom (.write clipCurReg 6 c1Reg)) (.atom (.write clipCurReg 7 c2Reg))

def clipInitScript : Script ClipRegs 10 :=
  .seq (.atom (.assignment (.clear clipNilReg)))
  (.seq (.atom (.assignment (.constant 0 clipZeroReg)))
  (.seq (.atom (.assignment (.constant 1 clipOneReg)))
  (.seq (.atom (.assignment (.copy clipPatchHeadReg clipCurReg)))
    (.atom (.assignment (.copy clipNilReg clipTailReg))))))

def clipLoopInitScript : Script ClipRegs 10 :=
  .branch (.equal clipCurReg clipNilReg)
    (.atom (.assignment (.copy clipOneReg clipTmpReg)))
    (.atom (.assignment (.copy clipNilReg clipTmpReg)))

def clipStepScript : Script ClipRegs 10 :=
  .seq (.atom (.assignment (.copy clipCurReg clipTailReg)))
  (.seq (.atom (.read clipCurReg 3 clipOwnerReg))
  (.seq (.atom (.read clipCurReg 4 clipNextReg))
  (.seq (.branch (.equal clipOwnerReg clipNilReg)
      (.atom (.write clipCurReg 5 clipZeroReg))
      (.atom (.write clipCurReg 5 clipOneReg)))
  (.seq (.branch (.equal clipNextReg clipNilReg)
      (clipWritePair clipNilReg clipNilReg)
      (.seq (.atom (.read clipNextReg 3 clipNextOwnerReg))
        (.branch (.equal clipOwnerReg clipNilReg)
          (clipWritePair clipNextOwnerReg clipNilReg)
          (.branch (.equal clipNextOwnerReg clipNilReg)
            (clipWritePair clipOwnerReg clipNilReg)
            (.branch (.equal clipOwnerReg clipNextOwnerReg)
              (clipWritePair clipNilReg clipNilReg)
              (clipWritePair clipOwnerReg clipNextOwnerReg))))))
  (.seq (.atom (.assignment (.copy clipNextReg clipCurReg)))
    (.branch (.equal clipCurReg clipNilReg)
      (.atom (.assignment (.copy clipOneReg clipTmpReg)))
      (.atom (.assignment (.copy clipNilReg clipTmpReg)))))))))

def clipHdrScript : Script ClipRegs 10 :=
  .branch (.equal clipRoofHdrReg clipNilReg)
    .skip
    (.seq (.atom (.write clipRoofHdrReg 4 clipPatchHeadReg))
      (.atom (.write clipRoofHdrReg 5 clipTailReg)))

def clipRoofClock (patchLen oldRoofLen : ℕ) : ℕ :=
  clipInitScript.cost + 1 +
  ((4 * oldRoofLen + 1) + 1 +
  (clipLoopInitScript.cost + 1 +
  ((patchLen * (clipStepScript.cost + 2) + 1) + 1 + clipHdrScript.cost)))

/-- Stage 3 physical routine:
1. Reclaims all replaced old roof records via `SymbolicClip.reclaimClipSym` (hardware `.release`),
2. Walks the marked patch chain updating per-node roof kind (field 5) and edge-crossing shortcut
   handles (fields 6--7) matching `clipRoofSym`,
3. Updates the optional bridge/roof header row (fields 4--5) with the new patch head and tail. -/
def clipRoofRoutine : Routine ClipRegs 10 :=
  Routine.seq clipCurReg (clipInitScript.code clipCurReg)
  (Routine.seq clipCurReg (DCH.Unified.Merger.SymbolicClip.reclaimClipSym 10)
  (Routine.seq clipCurReg (clipLoopInitScript.code clipCurReg)
  (Routine.seq clipCurReg
    (Routine.repeatWhile (.equal clipTmpReg clipNilReg) clipCurReg (clipStepScript.code clipCurReg))
    (clipHdrScript.code clipCurReg))))

private theorem patchListRows_erase {h : HeapFrame.Rows 10} {w : Word}
    {xs : List (ℕ × TaggedPoint)} {a : ℕ}
    (hp : PatchListRows h w xs) (hnot : a ∉ xs.map Prod.fst) :
    PatchListRows (h.erase a) w xs := by
  induction xs generalizing w with
  | nil =>
    cases w with
    | nil => trivial
    | ptr _ | scalar _ => exact False.elim hp
  | cons x rest ih =>
    cases w with
    | nil | scalar _ => exact False.elim hp
    | ptr b =>
      obtain ⟨rfl, row, hlk, h0, h1, h2, h4, hrest, hnd⟩ := hp
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      have hne : x.1 ≠ a := Ne.symm hnot.1
      exact ⟨rfl, row, (Finmap.lookup_erase_ne hne).trans hlk, h0, h1, h2, h4,
        ih hrest hnot.2, hnd⟩

private theorem patchListRows_clearedRows {h : HeapFrame.Rows 10} {w : Word}
    {xs : List (ℕ × TaggedPoint)} {rows : List ℕ}
    (hp : PatchListRows h w xs) (hdisj : ∀ a ∈ rows, a ∉ xs.map Prod.fst) :
    PatchListRows (DCH.PointerMachine.Arena.clearedRows h rows) w xs := by
  induction rows generalizing h with
  | nil => exact hp
  | cons r rs ih =>
    change PatchListRows (DCH.PointerMachine.Arena.clearedRows (h.erase r) rs) w xs
    exact ih (patchListRows_erase hp (hdisj r List.mem_cons_self))
      (fun a ha => hdisj a (List.mem_cons_of_mem _ ha))

private theorem clearedRows_lookup_of_not_mem {h : HeapFrame.Rows 10} {rows : List ℕ} {a : ℕ}
    (hnot : a ∉ rows) :
    (DCH.PointerMachine.Arena.clearedRows h rows).lookup a = h.lookup a := by
  induction rows generalizing h with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.mem_cons, not_or] at hnot
    change (DCH.PointerMachine.Arena.clearedRows (h.erase r) rs).lookup a = h.lookup a
    rw [ih hnot.2, Finmap.lookup_erase_ne hnot.1]

private theorem updatePatchRoofRow_eq (row : Fin 10 → Word) (nextOwner? : Option Word) :
    Function.update
      (Function.update
        (Function.update row 5 (roofKindWord (row 3))) 6
        (match nextOwner? with | none => .nil | some w => edgeCross1Word (row 3) w)) 7
      (match nextOwner? with | none => .nil | some w => edgeCross2Word (row 3) w) =
    updatePatchRoofRow row nextOwner? := rfl

private theorem heap_insert_insert (h : HeapFrame.Rows 10) (a : ℕ) (r1 r2 : Fin 10 → Word) :
    (h.insert a r1).insert a r2 = h.insert a r2 := by
  apply Finmap.ext_lookup
  intro b
  by_cases hb : b = a
  · subst hb; simp [Finmap.lookup_insert]
  · simp [Finmap.lookup_insert_of_ne _ hb]

private theorem patchListRows_of_updatePatchRoof {h : HeapFrame.Rows 10} {a : ℕ}
    {row : Fin 10 → Word} (hlk : h.lookup a = some row) (nextOwner? : Option Word)
    {w : Word} {xs : List (ℕ × TaggedPoint)} (hp : PatchListRows h w xs) :
    PatchListRows (h.insert a (updatePatchRoofRow row nextOwner?)) w xs := by
  let r1 : Fin 10 → Word := Function.update row 5 (roofKindWord (row 3))
  let c1 : Word := match nextOwner? with | none => .nil | some wn => edgeCross1Word (row 3) wn
  let c2 : Word := match nextOwner? with | none => .nil | some wn => edgeCross2Word (row 3) wn
  let r2 : Fin 10 → Word := Function.update r1 6 c1
  have h1 : PatchListRows (h.insert a r1) w xs :=
    patchListRows_of_update_field hlk (Or.inr (by decide : 5 ≤ (5 : Fin 10).val)) _ hp
  have hlk1 : (h.insert a r1).lookup a = some r1 := by simp [Finmap.lookup_insert]
  have h2 : PatchListRows ((h.insert a r1).insert a r2) w xs :=
    patchListRows_of_update_field hlk1 (Or.inr (by decide : 5 ≤ (6 : Fin 10).val)) c1 h1
  have hlk2 : ((h.insert a r1).insert a r2).lookup a = some r2 := by simp [Finmap.lookup_insert]
  have h3 : PatchListRows (((h.insert a r1).insert a r2).insert a (Function.update r2 7 c2)) w xs :=
    patchListRows_of_update_field hlk2 (Or.inr (by decide : 5 ≤ (7 : Fin 10).val)) c2 h2
  rw [heap_insert_insert, heap_insert_insert] at h3
  exact h3

private theorem clipWritePair_exec (c1Reg c2Reg : Fin ClipRegs) (s : Store ClipRegs 10)
    (a : ℕ) (row : Fin 10 → Word)
    (hcur : s.reg clipCurReg = .ptr a) (hlk : s.heap.lookup a = some row) :
    (clipWritePair c1Reg c2Reg).exec s =
      some ⟨s.reg, s.heap.insert a
        (Function.update (Function.update row 6 (s.reg c1Reg)) 7 (s.reg c2Reg))⟩ := by
  simp [clipWritePair, Script.exec, Atom.exec, hcur, hlk, Finmap.lookup_insert]

private theorem clipPut_of_ne (s : Store ClipRegs 10) {d r : Fin ClipRegs} (w : Word)
    (hne : r ≠ d) : (s.put d w).reg r = s.reg r := by
  simp [Store.put, Function.update_of_ne hne]

private theorem clipPut_self (s : Store ClipRegs 10) (d : Fin ClipRegs) (w : Word) :
    (s.put d w).reg d = w := by
  simp [Store.put]

private theorem clipStepScript_exec (s : Store ClipRegs 10) (pAddr : ℕ) (p : TaggedPoint)
    (rest : List (ℕ × TaggedPoint))
    (hcur : s.reg clipCurReg = .ptr pAddr)
    (hzero : s.reg clipZeroReg = .scalar 0)
    (hone : s.reg clipOneReg = .scalar 1)
    (hnil : s.reg clipNilReg = .nil)
    (hPatch : PatchListRows s.heap (.ptr pAddr) ((pAddr, p) :: rest)) :
    ∃ t, clipStepScript.exec s = some t ∧
      t.heap = (match rest with
        | [] => match s.heap.lookup pAddr with
            | none => s.heap
            | some row => s.heap.insert pAddr (updatePatchRoofRow row none)
        | (b, _) :: _ => match s.heap.lookup pAddr, s.heap.lookup b with
            | some row, some nextRow => s.heap.insert pAddr (updatePatchRoofRow row (some (nextRow 3)))
            | _, _ => s.heap) ∧
      t.reg clipCurReg = patchNextWord rest ∧
      t.reg clipTailReg = .ptr pAddr ∧
      t.reg clipTmpReg = (if rest.isEmpty then .scalar 1 else .nil) ∧
      t.reg clipPatchHeadReg = s.reg clipPatchHeadReg ∧
      t.reg clipRoofHdrReg = s.reg clipRoofHdrReg ∧
      t.reg clipOldRoofReg = s.reg clipOldRoofReg ∧
      t.reg clipZeroReg = .scalar 0 ∧
      t.reg clipOneReg = .scalar 1 ∧
      t.reg clipNilReg = .nil ∧
      PatchListRows t.heap (patchNextWord rest) rest := by
  obtain ⟨_, pRow, hpLk, _, _, _, hpNext, hRestPatch, hnd⟩ := hPatch
  let s1 := s.put clipTailReg (.ptr pAddr)
  let s2 := s1.put clipOwnerReg (pRow 3)
  let s3 := s2.put clipNextReg (pRow 4)
  have hs1Cur : s1.reg clipCurReg = .ptr pAddr := (clipPut_of_ne _ _ (by decide)).trans hcur
  have hs2Cur : s2.reg clipCurReg = .ptr pAddr := (clipPut_of_ne _ _ (by decide)).trans hs1Cur
  have hstep1 : (Script.atom (.assignment (.copy clipCurReg clipTailReg))).exec s = some s1 := by
    simp [Script.exec, Atom.exec, Assignment.eval, hcur, s1]
  have hstep2 : (Script.atom (.read clipCurReg 3 clipOwnerReg)).exec s1 = some s2 := by
    simp [Script.exec, Atom.exec, hs1Cur, show s1.heap = s.heap from rfl, hpLk, s2]
  have hstep3 : (Script.atom (.read clipCurReg 4 clipNextReg)).exec s2 = some s3 := by
    simp [Script.exec, Atom.exec, hs2Cur, show s2.heap = s.heap from rfl, hpLk, s3]
  have hs3Reg {r : Fin ClipRegs} (h1 : r ≠ clipTailReg) (h2 : r ≠ clipOwnerReg) (h3 : r ≠ clipNextReg) :
      s3.reg r = s.reg r :=
    (clipPut_of_ne _ _ h3).trans ((clipPut_of_ne _ _ h2).trans (clipPut_of_ne _ _ h1))
  have hs3Cur : s3.reg clipCurReg = .ptr pAddr := (hs3Reg (by decide) (by decide) (by decide)).trans hcur
  have hs3Tail : s3.reg clipTailReg = .ptr pAddr :=
    (clipPut_of_ne _ _ (by decide)).trans ((clipPut_of_ne _ _ (by decide)).trans (clipPut_self _ _ _))
  have hs3Own : s3.reg clipOwnerReg = pRow 3 :=
    (clipPut_of_ne _ _ (by decide)).trans (clipPut_self _ _ _)
  have hs3Next : s3.reg clipNextReg = patchNextWord rest := (clipPut_self _ _ _).trans hpNext
  have hs3Nil : s3.reg clipNilReg = .nil := (hs3Reg (by decide) (by decide) (by decide)).trans hnil
  have hs3Zero : s3.reg clipZeroReg = .scalar 0 := (hs3Reg (by decide) (by decide) (by decide)).trans hzero
  have hs3One : s3.reg clipOneReg = .scalar 1 := (hs3Reg (by decide) (by decide) (by decide)).trans hone
  have hs3Head : s3.reg clipPatchHeadReg = s.reg clipPatchHeadReg := hs3Reg (by decide) (by decide) (by decide)
  have hs3Hdr : s3.reg clipRoofHdrReg = s.reg clipRoofHdrReg := hs3Reg (by decide) (by decide) (by decide)
  have hs3Old : s3.reg clipOldRoofReg = s.reg clipOldRoofReg := hs3Reg (by decide) (by decide) (by decide)
  have hs3Heap : s3.heap = s.heap := rfl
  let row5 := Function.update pRow 5 (roofKindWord (pRow 3))
  let s4 : Store ClipRegs 10 := {s3 with heap := s.heap.insert pAddr row5}
  have hkind : (Script.branch (.equal clipOwnerReg clipNilReg)
      (.atom (.write clipCurReg 5 clipZeroReg))
      (.atom (.write clipCurReg 5 clipOneReg))).exec s3 = some s4 := by
    by_cases ho : pRow 3 = .nil
    · have ht : (Comparison.equal clipOwnerReg clipNilReg).target s3 = some true := by
        simp [Comparison.target, hs3Own, hs3Nil, ho]
      simp only [Script.exec, ht, Option.bind_some, ↓reduceIte, Atom.exec, hs3Cur, hs3Heap, hpLk, hs3Zero]
      simp [s4, row5, roofKindWord, ho]
    · have ht : (Comparison.equal clipOwnerReg clipNilReg).target s3 = some false := by
        simp [Comparison.target, hs3Own, hs3Nil, ho]
      simp only [Script.exec, ht, Option.bind_some, Bool.false_eq_true, ↓reduceIte, Atom.exec, hs3Cur,
        hs3Heap, hpLk, hs3One]
      simp [s4, row5, roofKindWord, ho]
  have hs4LkP : s4.heap.lookup pAddr = some row5 := by simp [s4, Finmap.lookup_insert]
  cases rest with
  | nil =>
    let s5 : Store ClipRegs 10 := ⟨s4.reg, s.heap.insert pAddr (updatePatchRoofRow pRow none)⟩
    have hedge : (Script.branch (.equal clipNextReg clipNilReg)
        (clipWritePair clipNilReg clipNilReg)
        (.seq (.atom (.read clipNextReg 3 clipNextOwnerReg))
          (.branch (.equal clipOwnerReg clipNilReg)
            (clipWritePair clipNextOwnerReg clipNilReg)
            (.branch (.equal clipNextOwnerReg clipNilReg)
              (clipWritePair clipOwnerReg clipNilReg)
              (.branch (.equal clipOwnerReg clipNextOwnerReg)
                (clipWritePair clipNilReg clipNilReg)
                (clipWritePair clipOwnerReg clipNextOwnerReg)))))).exec s4 = some s5 := by
      have htest : (Comparison.equal clipNextReg clipNilReg).target s4 = some true := by
        simp [Comparison.target, s4, hs3Next, patchNextWord, hs3Nil]
      simp only [Script.exec, htest, Option.bind_some, ↓reduceIte]
      rw [clipWritePair_exec clipNilReg clipNilReg s4 pAddr row5 hs3Cur hs4LkP]
      have hs4Nil : s4.reg clipNilReg = .nil := hs3Nil
      have hs4H : s4.heap = s.heap.insert pAddr row5 := rfl
      rw [hs4H, heap_insert_insert, hs4Nil]
      rfl
    let t := (s5.put clipCurReg (s5.reg clipNextReg)).put clipTmpReg (s5.reg clipOneReg)
    have htCur5 : (s5.put clipCurReg (s5.reg clipNextReg)).reg clipCurReg = .nil :=
      (clipPut_self _ _ _).trans hs3Next
    have htNil5 : (s5.put clipCurReg (s5.reg clipNextReg)).reg clipNilReg = .nil :=
      (clipPut_of_ne _ _ (by decide)).trans hs3Nil
    have hfin : (Script.seq (.atom (.assignment (.copy clipNextReg clipCurReg)))
        (.branch (.equal clipCurReg clipNilReg)
          (.atom (.assignment (.copy clipOneReg clipTmpReg)))
          (.atom (.assignment (.copy clipNilReg clipTmpReg))))).exec s5 = some t := by
      have htest : (Comparison.equal clipCurReg clipNilReg).target (s5.put clipCurReg (s5.reg clipNextReg)) = some true := by
        simp [Comparison.target, htCur5, htNil5]
      have h1 : (s5.put clipCurReg (s5.reg clipNextReg)).reg clipOneReg = s5.reg clipOneReg :=
        clipPut_of_ne _ _ (by decide)
      simp only [Script.exec, Atom.exec, Assignment.eval, Option.bind_some, htest, ↓reduceIte, h1, t]
    have htReg {r : Fin ClipRegs} (h1 : r ≠ clipCurReg) (h2 : r ≠ clipTmpReg) : t.reg r = s3.reg r :=
      (clipPut_of_ne _ _ h2).trans (clipPut_of_ne _ _ h1)
    refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · simp only [clipStepScript, Script.exec]
      simp only [Script.exec] at hstep1 hstep2 hstep3 hkind hedge hfin
      rw [hstep1, Option.bind_some, hstep2, Option.bind_some, hstep3, Option.bind_some,
          hkind, Option.bind_some, hedge, Option.bind_some, hfin]
    · simp [t, Store.put, s5, hpLk]
    · exact (clipPut_of_ne _ _ (by decide)).trans htCur5
    · exact (htReg (by decide) (by decide)).trans hs3Tail
    · exact (clipPut_self _ _ _).trans hs3One
    · exact (htReg (by decide) (by decide)).trans hs3Head
    · exact (htReg (by decide) (by decide)).trans hs3Hdr
    · exact (htReg (by decide) (by decide)).trans hs3Old
    · exact (htReg (by decide) (by decide)).trans hs3Zero
    · exact (htReg (by decide) (by decide)).trans hs3One
    · exact (htReg (by decide) (by decide)).trans hs3Nil
  | cons nxt rest' =>
    rcases nxt with ⟨bAddr, q⟩
    rw [hpNext] at hRestPatch
    have hRestCopy := hRestPatch
    obtain ⟨_, bRow, hbLk, _, _, _, _, _, _⟩ := hRestPatch
    have hba : bAddr ≠ pAddr := by
      have hnd' := List.nodup_cons.mp hnd
      intro e; subst e; exact hnd'.1 (by simp)
    have hs4LkB : s4.heap.lookup bAddr = some bRow := by
      simp [s4, Finmap.lookup_insert_of_ne _ hba, hbLk]
    let s4b := s4.put clipNextOwnerReg (bRow 3)
    have hreadB : (Script.atom (.read clipNextReg 3 clipNextOwnerReg)).exec s4 = some s4b := by
      simp [Script.exec, Atom.exec, s4, hs3Next, patchNextWord, hs4LkB, s4b]
    have hs4bReg {r : Fin ClipRegs} (hr : r ≠ clipNextOwnerReg) : s4b.reg r = s3.reg r :=
      clipPut_of_ne _ _ hr
    have hs4bCur : s4b.reg clipCurReg = .ptr pAddr := (hs4bReg (by decide)).trans hs3Cur
    have hs4bOwn : s4b.reg clipOwnerReg = pRow 3 := (hs4bReg (by decide)).trans hs3Own
    have hs4bNextOwn : s4b.reg clipNextOwnerReg = bRow 3 := clipPut_self _ _ _
    have hs4bNil : s4b.reg clipNilReg = .nil := (hs4bReg (by decide)).trans hs3Nil
    have hs4bLkP : s4b.heap.lookup pAddr = some row5 := hs4LkP
    have hs4bHeap : s4b.heap = s.heap.insert pAddr row5 := rfl
    let s5 : Store ClipRegs 10 := ⟨s4b.reg, s.heap.insert pAddr (updatePatchRoofRow pRow (some (bRow 3)))⟩
    have hcross : (Script.branch (.equal clipOwnerReg clipNilReg)
        (clipWritePair clipNextOwnerReg clipNilReg)
        (.branch (.equal clipNextOwnerReg clipNilReg)
          (clipWritePair clipOwnerReg clipNilReg)
          (.branch (.equal clipOwnerReg clipNextOwnerReg)
            (clipWritePair clipNilReg clipNilReg)
            (clipWritePair clipOwnerReg clipNextOwnerReg)))).exec s4b = some s5 := by
      by_cases hv : pRow 3 = .nil
      · have ht1 : (Comparison.equal clipOwnerReg clipNilReg).target s4b = some true := by
          simp [Comparison.target, hs4bOwn, hs4bNil, hv]
        simp only [Script.exec, ht1, Option.bind_some, ↓reduceIte]
        rw [clipWritePair_exec clipNextOwnerReg clipNilReg s4b pAddr row5 hs4bCur hs4bLkP,
            hs4bHeap, heap_insert_insert, hs4bNextOwn, hs4bNil]
        simp [s5, row5, updatePatchRoofRow, edgeCross1Word, edgeCross2Word, hv]
      · have ht1 : (Comparison.equal clipOwnerReg clipNilReg).target s4b = some false := by
          simp [Comparison.target, hs4bOwn, hs4bNil, hv]
        simp only [Script.exec, ht1, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
        by_cases hw : bRow 3 = .nil
        · have ht2 : (Comparison.equal clipNextOwnerReg clipNilReg).target s4b = some true := by
            simp [Comparison.target, hs4bNextOwn, hs4bNil, hw]
          simp only [ht2, Option.bind_some, ↓reduceIte]
          rw [clipWritePair_exec clipOwnerReg clipNilReg s4b pAddr row5 hs4bCur hs4bLkP,
              hs4bHeap, heap_insert_insert, hs4bOwn, hs4bNil]
          simp [s5, row5, updatePatchRoofRow, edgeCross1Word, edgeCross2Word, hv, hw]
        · have ht2 : (Comparison.equal clipNextOwnerReg clipNilReg).target s4b = some false := by
            simp [Comparison.target, hs4bNextOwn, hs4bNil, hw]
          simp only [ht2, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
          by_cases heq : pRow 3 = bRow 3
          · have ht3 : (Comparison.equal clipOwnerReg clipNextOwnerReg).target s4b = some true := by
              simp [Comparison.target, hs4bOwn, hs4bNextOwn, heq]
            simp only [ht3, Option.bind_some, ↓reduceIte]
            rw [clipWritePair_exec clipNilReg clipNilReg s4b pAddr row5 hs4bCur hs4bLkP,
                hs4bHeap, heap_insert_insert, hs4bNil]
            simp [s5, row5, updatePatchRoofRow, edgeCross1Word, edgeCross2Word, hw, heq]
          · have ht3 : (Comparison.equal clipOwnerReg clipNextOwnerReg).target s4b = some false := by
              simp [Comparison.target, hs4bOwn, hs4bNextOwn, heq]
            simp only [ht3, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
            rw [clipWritePair_exec clipOwnerReg clipNextOwnerReg s4b pAddr row5 hs4bCur hs4bLkP,
                hs4bHeap, heap_insert_insert, hs4bOwn, hs4bNextOwn]
            simp [s5, row5, updatePatchRoofRow, edgeCross1Word, edgeCross2Word, hv, hw, heq]
    have hedge : (Script.branch (.equal clipNextReg clipNilReg)
        (clipWritePair clipNilReg clipNilReg)
        (.seq (.atom (.read clipNextReg 3 clipNextOwnerReg))
          (.branch (.equal clipOwnerReg clipNilReg)
            (clipWritePair clipNextOwnerReg clipNilReg)
            (.branch (.equal clipNextOwnerReg clipNilReg)
              (clipWritePair clipOwnerReg clipNilReg)
              (.branch (.equal clipOwnerReg clipNextOwnerReg)
                (clipWritePair clipNilReg clipNilReg)
                (clipWritePair clipOwnerReg clipNextOwnerReg)))))).exec s4 = some s5 := by
      have htest : (Comparison.equal clipNextReg clipNilReg).target s4 = some false := by
        simp [Comparison.target, s4, hs3Next, patchNextWord, hs3Nil]
      simp only [Script.exec, htest, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
      have hr : (Script.atom (.read clipNextReg 3 clipNextOwnerReg)).exec s4 = some s4b := hreadB
      simp only [Script.exec] at hr hcross
      rw [hr, Option.bind_some, hcross]
    let t := (s5.put clipCurReg (s5.reg clipNextReg)).put clipTmpReg (s5.reg clipNilReg)
    have htCur5 : (s5.put clipCurReg (s5.reg clipNextReg)).reg clipCurReg = .ptr bAddr :=
      (clipPut_self _ _ _).trans ((hs4bReg (by decide)).trans hs3Next)
    have htNil5 : (s5.put clipCurReg (s5.reg clipNextReg)).reg clipNilReg = .nil :=
      (clipPut_of_ne _ _ (by decide)).trans hs4bNil
    have hfin : (Script.seq (.atom (.assignment (.copy clipNextReg clipCurReg)))
        (.branch (.equal clipCurReg clipNilReg)
          (.atom (.assignment (.copy clipOneReg clipTmpReg)))
          (.atom (.assignment (.copy clipNilReg clipTmpReg))))).exec s5 = some t := by
      have htest : (Comparison.equal clipCurReg clipNilReg).target (s5.put clipCurReg (s5.reg clipNextReg)) = some false := by
        simp [Comparison.target, htCur5, htNil5]
      have h1 : (s5.put clipCurReg (s5.reg clipNextReg)).reg clipNilReg = s5.reg clipNilReg :=
        clipPut_of_ne _ _ (by decide)
      simp only [Script.exec, Atom.exec, Assignment.eval, Option.bind_some, htest, Bool.false_eq_true,
        ↓reduceIte, h1, t]
    have htReg {r : Fin ClipRegs} (h1 : r ≠ clipCurReg) (h2 : r ≠ clipTmpReg) (h3 : r ≠ clipNextOwnerReg) :
        t.reg r = s3.reg r :=
      (clipPut_of_ne _ _ h2).trans ((clipPut_of_ne _ _ h1).trans (hs4bReg h3))
    refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [clipStepScript, Script.exec]
      simp only [Script.exec] at hstep1 hstep2 hstep3 hkind hedge hfin
      rw [hstep1, Option.bind_some, hstep2, Option.bind_some, hstep3, Option.bind_some,
          hkind, Option.bind_some, hedge, Option.bind_some, hfin]
    · simp [t, Store.put, s5, hpLk, hbLk]
    · exact (clipPut_of_ne _ _ (by decide)).trans htCur5
    · exact (htReg (by decide) (by decide) (by decide)).trans hs3Tail
    · exact (clipPut_self _ _ _).trans hs4bNil
    · exact (htReg (by decide) (by decide) (by decide)).trans hs3Head
    · exact (htReg (by decide) (by decide) (by decide)).trans hs3Hdr
    · exact (htReg (by decide) (by decide) (by decide)).trans hs3Old
    · exact (htReg (by decide) (by decide) (by decide)).trans hs3Zero
    · exact (htReg (by decide) (by decide) (by decide)).trans hs3One
    · exact (htReg (by decide) (by decide) (by decide)).trans hs3Nil
    · change PatchListRows (s.heap.insert pAddr (updatePatchRoofRow pRow (some (bRow 3))))
        (patchNextWord ((bAddr, q) :: rest')) ((bAddr, q) :: rest')
      exact patchListRows_of_updatePatchRoof hpLk (some (bRow 3)) hRestCopy

private theorem clipLoop_runs (patch : List (ℕ × TaggedPoint)) (s : Store ClipRegs 10)
    (hcur : s.reg clipCurReg = patchNextWord patch)
    (htmp : s.reg clipTmpReg = (if patch.isEmpty then .scalar 1 else .nil))
    (hzero : s.reg clipZeroReg = .scalar 0)
    (hone : s.reg clipOneReg = .scalar 1)
    (hnil : s.reg clipNilReg = .nil)
    (hPatch : PatchListRows s.heap (patchNextWord patch) patch) :
    ∃ t, (Routine.repeatWhile (.equal clipTmpReg clipNilReg) clipCurReg (clipStepScript.code clipCurReg)).Runs s t
        (patch.length * (clipStepScript.cost + 2) + 1) s.size ∧
      t.heap = clipPatchListHeap s.heap patch ∧
      t.size = s.size ∧
      t.reg clipCurReg = .nil ∧
      t.reg clipTailReg = (if patch.isEmpty then s.reg clipTailReg else patchLastWord patch) ∧
      t.reg clipPatchHeadReg = s.reg clipPatchHeadReg ∧
      t.reg clipRoofHdrReg = s.reg clipRoofHdrReg ∧
      t.reg clipOldRoofReg = s.reg clipOldRoofReg ∧
      t.reg clipNilReg = .nil := by
  induction patch generalizing s with
  | nil =>
    have hdone : (Comparison.equal clipTmpReg clipNilReg).target s = some false := by
      simp [Comparison.target, htmp, hnil]
    refine ⟨s, by simpa using Routine.while_done (reg := clipCurReg) (body := clipStepScript.code clipCurReg) hdone,
      rfl, rfl, hcur, by simp, rfl, rfl, rfl, hnil⟩
  | cons x rest ih =>
    rcases x with ⟨pAddr, p⟩
    have hgo : (Comparison.equal clipTmpReg clipNilReg).target s = some true := by
      simp [Comparison.target, htmp, hnil]
    obtain ⟨u, huExec, huHeap, huCur, huTail, huTmp, huHead, huHdr, huOld, huZero, huOne, huNil, huPatch⟩ :=
      clipStepScript_exec s pAddr p rest hcur hzero hone hnil hPatch
    obtain ⟨hstep, huSize⟩ := clipStepScript.sound clipCurReg huExec
    obtain ⟨t, hloop, htHeap, htSize, htCur, htTail, htHead, htHdr, htOld, htNil⟩ :=
      ih u huCur huTmp huZero huOne huNil huPatch
    have hrun := Routine.while_step hgo hstep hloop
    have htime : clipStepScript.cost + 2 + (rest.length * (clipStepScript.cost + 2) + 1) =
        (rest.length + 1) * (clipStepScript.cost + 2) + 1 := by ring
    have hpeak : max (max s.size s.size) (max u.size u.size) = s.size := by
      rw [huSize]; simp
    refine ⟨t, by simpa only [List.length_cons, htime, hpeak] using hrun, ?_, htSize.trans huSize,
      htCur, ?_, htHead.trans huHead, htHdr.trans huHdr, htOld.trans huOld, htNil⟩
    · cases rest with
      | nil => rw [htHeap, huHeap]; rfl
      | cons y ys =>
        rcases y with ⟨b, q⟩
        rw [htHeap, huHeap]; rfl
    · cases rest with
      | nil => simpa only [List.isEmpty_nil, List.isEmpty_cons, ↓reduceIte, Bool.false_eq_true,
          patchLastWord, huTail] using htTail
      | cons y ys => simpa only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          patchLastWord] using htTail

theorem clipPatchListHeap_keys (h : HeapFrame.Rows 10) (patch : List (ℕ × TaggedPoint)) :
    (clipPatchListHeap h patch).keys = h.keys := by
  induction patch generalizing h with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨a, p⟩
    cases rest with
    | nil =>
      simp only [clipPatchListHeap]
      cases hlk : h.lookup a with
      | none => rfl
      | some row => exact insert_update_keys h hlk _
    | cons y ys =>
      rcases y with ⟨b, q⟩
      simp only [clipPatchListHeap]
      cases hlkA : h.lookup a with
      | none => exact ih h
      | some rowA =>
        cases hlkB : h.lookup b with
        | none => exact ih h
        | some rowB => exact (ih _).trans (insert_update_keys h hlkA _)

theorem clipPatchListHeap_lookup_not_mem (h : HeapFrame.Rows 10) (patch : List (ℕ × TaggedPoint))
    {a : ℕ} (hnot : a ∉ patch.map Prod.fst) :
    (clipPatchListHeap h patch).lookup a = h.lookup a := by
  induction patch generalizing h with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨xAddr, p⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    cases rest with
    | nil =>
      simp only [clipPatchListHeap]
      cases hlk : h.lookup xAddr with
      | none => rfl
      | some row => exact Finmap.lookup_insert_of_ne _ hnot.1
    | cons y ys =>
      rcases y with ⟨bAddr, q⟩
      simp only [clipPatchListHeap]
      cases hlkA : h.lookup xAddr with
      | none => exact ih h hnot.2
      | some rowA =>
        cases hlkB : h.lookup bAddr with
        | none => exact ih h hnot.2
        | some rowB =>
          rw [ih _ hnot.2, Finmap.lookup_insert_of_ne _ hnot.1]

theorem updateRoofHeaderHeap_keys (hdr : Option ℕ) (patch : List (ℕ × TaggedPoint))
    (h : HeapFrame.Rows 10) :
    (updateRoofHeaderHeap hdr patch h).keys = h.keys := by
  cases hdr with
  | none => rfl
  | some hdrAddr =>
    simp only [updateRoofHeaderHeap]
    cases hlk : h.lookup hdrAddr with
    | none => rfl
    | some row => exact insert_update_keys h hlk _

theorem clipRoofHeap_keys (oldRoofRows : List ℕ) (hdr : Option ℕ)
    (patch : List (ℕ × TaggedPoint)) (h : HeapFrame.Rows 10) :
    (clipRoofHeap oldRoofRows hdr patch h).keys = h.keys \ oldRoofRows.toFinset := by
  rw [clipRoofHeap, updateRoofHeaderHeap_keys, clipPatchListHeap_keys,
    DCH.PointerMachine.Arena.clearedRows_keys]

theorem clipRoofRoutine_runs (s : Store ClipRegs 10)
    (patch : List (ℕ × TaggedPoint)) (oldRoofRows : List ℕ) (hdr : Option ℕ)
    (hhead : s.reg clipPatchHeadReg = patchNextWord patch)
    (hold : s.reg clipOldRoofReg = DCH.PointerMachine.Arena.front oldRoofRows .nil)
    (hhdr : match hdr with
      | none => s.reg clipRoofHdrReg = .nil
      | some hdrAddr => s.reg clipRoofHdrReg = .ptr hdrAddr ∧ hdrAddr ∈ s.heap ∧ hdrAddr ∉ oldRoofRows)
    (hOldNd : oldRoofRows.Nodup)
    (hOldOwn : DCH.Unified.Merger.SymbolicClip.OwnershipRows s.heap oldRoofRows)
    (hPatch : PatchListRows s.heap (patchNextWord patch) patch)
    (hPatchDisj : ∀ a ∈ oldRoofRows, a ∉ patch.map Prod.fst) :
    ∃ t, clipRoofRoutine.Runs s t (clipRoofClock patch.length oldRoofRows.length) s.size ∧
      t.heap = clipRoofHeap oldRoofRows hdr patch s.heap ∧
      t.heap.keys = s.heap.keys \ oldRoofRows.toFinset ∧
      t.reg clipPatchHeadReg = patchNextWord patch ∧
      t.reg clipTailReg = patchLastWord patch ∧
      t.reg clipOldRoofReg = .nil ∧
      t.reg clipRoofHdrReg = s.reg clipRoofHdrReg := by
  -- Step 1: clipInitScript
  let s1a := s.put clipNilReg .nil
  let s1b := s1a.put clipZeroReg (.scalar 0)
  let s1c := s1b.put clipOneReg (.scalar 1)
  let s1d := s1c.put clipCurReg (s.reg clipPatchHeadReg)
  let s1 := s1d.put clipTailReg .nil
  have h1cHead : s1c.reg clipPatchHeadReg = s.reg clipPatchHeadReg :=
    (clipPut_of_ne _ _ (by decide)).trans ((clipPut_of_ne _ _ (by decide)).trans (clipPut_of_ne _ _ (by decide)))
  have h1dNil : s1d.reg clipNilReg = .nil :=
    (clipPut_of_ne _ _ (by decide)).trans ((clipPut_of_ne _ _ (by decide)).trans
      ((clipPut_of_ne _ _ (by decide)).trans (clipPut_self _ _ _)))
  have hinitExec : clipInitScript.exec s = some s1 := by
    simp only [clipInitScript, Script.exec, Atom.exec, Assignment.eval, Option.bind_some]
    change some ((s1c.put clipCurReg (s1c.reg clipPatchHeadReg)).put clipTailReg
      ((s1c.put clipCurReg (s1c.reg clipPatchHeadReg)).reg clipNilReg)) = some s1
    rw [h1cHead]
    change some (s1d.put clipTailReg (s1d.reg clipNilReg)) = some s1
    rw [h1dNil]
  obtain ⟨hr1, hsz1⟩ := clipInitScript.sound clipCurReg hinitExec
  have hh1 : s1.heap = s.heap := rfl
  have hs1Pres {r : Fin ClipRegs} (h1 : r ≠ clipNilReg) (h2 : r ≠ clipZeroReg)
      (h3 : r ≠ clipOneReg) (h4 : r ≠ clipCurReg) (h5 : r ≠ clipTailReg) : s1.reg r = s.reg r :=
    (clipPut_of_ne _ _ h5).trans ((clipPut_of_ne _ _ h4).trans ((clipPut_of_ne _ _ h3).trans
      ((clipPut_of_ne _ _ h2).trans (clipPut_of_ne _ _ h1))))
  have hs1Old : s1.reg clipOldRoofReg = DCH.PointerMachine.Arena.front oldRoofRows .nil :=
    (hs1Pres (by decide) (by decide) (by decide) (by decide) (by decide)).trans hold
  have hs1Nil : s1.reg clipNilReg = .nil := (clipPut_of_ne _ _ (by decide)).trans h1dNil
  have hs1Head : s1.reg clipPatchHeadReg = patchNextWord patch :=
    (hs1Pres (by decide) (by decide) (by decide) (by decide) (by decide)).trans hhead
  have hs1Cur : s1.reg clipCurReg = patchNextWord patch :=
    (clipPut_of_ne _ _ (by decide)).trans ((clipPut_self _ _ _).trans hhead)
  have hs1Tail : s1.reg clipTailReg = .nil := clipPut_self _ _ _
  have hs1Zero : s1.reg clipZeroReg = .scalar 0 :=
    (clipPut_of_ne _ _ (by decide)).trans ((clipPut_of_ne _ _ (by decide)).trans
      ((clipPut_of_ne _ _ (by decide)).trans (clipPut_self _ _ _)))
  have hs1One : s1.reg clipOneReg = .scalar 1 :=
    (clipPut_of_ne _ _ (by decide)).trans ((clipPut_of_ne _ _ (by decide)).trans (clipPut_self _ _ _))
  have hs1Hdr : s1.reg clipRoofHdrReg = s.reg clipRoofHdrReg :=
    hs1Pres (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Step 2: reclaimClipSym 10 (real hardware .release of all oldRoofRows)
  obtain ⟨s2, hr2, hh2, _, hs2Old, hs2Nil, hs2Ports⟩ :=
    DCH.Unified.Merger.SymbolicClip.reclaimClipSym_runs 10 s1 oldRoofRows hOldNd hOldOwn hs1Old hs1Nil
  change s2.reg clipOldRoofReg = .nil at hs2Old
  change s2.reg clipNilReg = .nil at hs2Nil
  have hsz2Le : s2.size ≤ s.size := by
    rw [Store.size, hh2, hh1, DCH.PointerMachine.Arena.clearedRows_keys]
    exact Finset.card_le_card Finset.sdiff_subset
  have hs2Cur : s2.reg clipCurReg = patchNextWord patch := (hs2Ports 1).trans hs1Cur
  have hs2Head : s2.reg clipPatchHeadReg = patchNextWord patch := (hs2Ports 0).trans hs1Head
  have hs2Tail : s2.reg clipTailReg = .nil := (hs2Ports 5).trans hs1Tail
  have hs2Hdr : s2.reg clipRoofHdrReg = s.reg clipRoofHdrReg := (hs2Ports 6).trans hs1Hdr
  have hs2Zero : s2.reg clipZeroReg = .scalar 0 := (hs2Ports 7).trans hs1Zero
  have hs2One : s2.reg clipOneReg = .scalar 1 := (hs2Ports 8).trans hs1One
  -- Step 3: clipLoopInitScript
  have hLoopInit : ∃ s3, clipLoopInitScript.exec s2 = some s3 ∧ s3.heap = s2.heap ∧
      s3.reg clipTmpReg = (if patch.isEmpty then .scalar 1 else .nil) ∧
      ∀ r : Fin ClipRegs, r ≠ clipTmpReg → s3.reg r = s2.reg r := by
    cases patch with
    | nil =>
      let s3 := s2.put clipTmpReg (s2.reg clipOneReg)
      refine ⟨s3, ?_, rfl, by simp [s3, Store.put, hs2One],
        fun r hr => by simp [s3, Store.put, Function.update_of_ne hr]⟩
      have ht : (Comparison.equal clipCurReg clipNilReg).target s2 = some true := by
        simp [Comparison.target, hs2Cur, patchNextWord, hs2Nil]
      simp [clipLoopInitScript, Script.exec, ht, Atom.exec, Assignment.eval, s3]
    | cons x xs =>
      let s3 := s2.put clipTmpReg (s2.reg clipNilReg)
      refine ⟨s3, ?_, rfl, by simp [s3, Store.put, hs2Nil],
        fun r hr => by simp [s3, Store.put, Function.update_of_ne hr]⟩
      have ht : (Comparison.equal clipCurReg clipNilReg).target s2 = some false := by
        simp [Comparison.target, hs2Cur, patchNextWord, hs2Nil]
      simp [clipLoopInitScript, Script.exec, ht, Atom.exec, Assignment.eval, s3]
  obtain ⟨s3, hliExec, hh3, hs3Tmp, hpres3⟩ := hLoopInit
  obtain ⟨hr3, hsz3⟩ := clipLoopInitScript.sound clipCurReg hliExec
  have hs3Patch : PatchListRows s3.heap (patchNextWord patch) patch := by
    rw [hh3, hh2, hh1]
    exact patchListRows_clearedRows hPatch hPatchDisj
  -- Step 4: repeatWhile clipStepScript
  obtain ⟨s4, hr4, hh4, hsz4, _, hs4Tail, hs4Head, hs4Hdr, hs4Old, hs4Nil⟩ :=
    clipLoop_runs patch s3
      ((hpres3 clipCurReg (by decide)).trans hs2Cur)
      hs3Tmp
      ((hpres3 clipZeroReg (by decide)).trans hs2Zero)
      ((hpres3 clipOneReg (by decide)).trans hs2One)
      ((hpres3 clipNilReg (by decide)).trans hs2Nil)
      hs3Patch
  have hs4Head' : s4.reg clipPatchHeadReg = patchNextWord patch :=
    hs4Head.trans ((hpres3 clipPatchHeadReg (by decide)).trans hs2Head)
  have hs4Tail' : s4.reg clipTailReg = patchLastWord patch := by
    rw [hs4Tail]
    cases patch with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, patchLastWord]
      exact (hpres3 clipTailReg (by decide)).trans hs2Tail
    | cons x xs => simp
  have hs4Hdr' : s4.reg clipRoofHdrReg = s.reg clipRoofHdrReg :=
    hs4Hdr.trans ((hpres3 clipRoofHdrReg (by decide)).trans hs2Hdr)
  have hs4Old' : s4.reg clipOldRoofReg = .nil :=
    hs4Old.trans ((hpres3 clipOldRoofReg (by decide)).trans hs2Old)
  have hs4Heap' : s4.heap = clipPatchListHeap (DCH.PointerMachine.Arena.clearedRows s.heap oldRoofRows) patch := by
    rw [hh4, hh3, hh2, hh1]
  have hsz4Le : s4.size ≤ s.size := by
    rw [hsz4, hsz3]; exact hsz2Le
  -- Step 5: clipHdrScript
  have hHdrStep : ∃ t, clipHdrScript.exec s4 = some t ∧
      t.heap = updateRoofHeaderHeap hdr patch s4.heap ∧
      t.reg = s4.reg := by
    cases hdr with
    | none =>
      have hnilHdr : s4.reg clipRoofHdrReg = .nil := hs4Hdr'.trans hhdr
      refine ⟨s4, ?_, rfl, rfl⟩
      simp [clipHdrScript, Script.exec, Comparison.target, hnilHdr, hs4Nil]
    | some hdrAddr =>
      obtain ⟨hHdrPtr, hHdrLive, hHdrNotOld⟩ := hhdr
      have hs4HdrPtr : s4.reg clipRoofHdrReg = .ptr hdrAddr := hs4Hdr'.trans hHdrPtr
      have hHdrIn4 : hdrAddr ∈ s4.heap.keys := by
        rw [hs4Heap', clipPatchListHeap_keys, DCH.PointerMachine.Arena.clearedRows_keys]
        exact Finset.mem_sdiff.mpr ⟨Finmap.mem_keys.mpr hHdrLive, by simpa using hHdrNotOld⟩
      obtain ⟨hRow, hHdrLk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hHdrIn4)
      let t : Store ClipRegs 10 :=
        ⟨s4.reg, s4.heap.insert hdrAddr
          (Function.update (Function.update hRow 4 (patchNextWord patch)) 5 (patchLastWord patch))⟩
      refine ⟨t, ?_, ?_, rfl⟩
      · have ht : (Comparison.equal clipRoofHdrReg clipNilReg).target s4 = some false := by
          simp [Comparison.target, hs4HdrPtr, hs4Nil]
        simp [clipHdrScript, Script.exec, ht, Atom.exec, hs4HdrPtr, hHdrLk, hs4Head', hs4Tail',
          Finmap.lookup_insert, t]
      · simp [t, updateRoofHeaderHeap, hHdrLk]
  obtain ⟨t, htExec, htHeap, htReg⟩ := hHdrStep
  obtain ⟨hr5, _⟩ := clipHdrScript.sound clipCurReg htExec
  have hall :=
    Routine.seq_runs clipCurReg hr1
    (Routine.seq_runs clipCurReg hr2
    (Routine.seq_runs clipCurReg hr3
    (Routine.seq_runs clipCurReg hr4 hr5)))
  have hpeak : max s.size (max s1.size (max s2.size (max s3.size s4.size))) ≤ s.size := by
    rw [hsz1, hsz3]; omega
  refine ⟨t, hall.mono (by dsimp [clipRoofClock]; omega) hpeak, ?_, ?_,
    htReg ▸ hs4Head', htReg ▸ hs4Tail', htReg ▸ hs4Old', htReg ▸ hs4Hdr'⟩
  · rw [htHeap, hs4Heap']; rfl
  · rw [htHeap, hs4Heap']
    exact clipRoofHeap_keys oldRoofRows hdr patch s.heap

/-! ### Stage 3 roof-decoding and `clipRoofSym` correspondence -/

theorem clipPatchListHeap_preserves_low (h : HeapFrame.Rows 10)
    (patch : List (ℕ × TaggedPoint)) {a : ℕ} {row : Fin 10 → Word}
    (hlk : h.lookup a = some row) :
    ∃ row', (clipPatchListHeap h patch).lookup a = some row' ∧
      ∀ f : Fin 10, f.val ≤ 4 → row' f = row f := by
  induction patch generalizing h row with
  | nil => exact ⟨row, hlk, fun _ _ => rfl⟩
  | cons x rest ih =>
    rcases x with ⟨xAddr, p⟩
    cases rest with
    | nil =>
      simp only [clipPatchListHeap]
      cases hlkX : h.lookup xAddr with
      | none => exact ⟨row, hlk, fun _ _ => rfl⟩
      | some rowX =>
        by_cases hax : a = xAddr
        · subst hax
          rw [hlkX] at hlk; cases hlk
          refine ⟨updatePatchRoofRow row none, by simp [Finmap.lookup_insert], ?_⟩
          intro f hf
          have hf7 : f ≠ 7 := fun e => by subst e; omega
          have hf6 : f ≠ 6 := fun e => by subst e; omega
          have hf5 : f ≠ 5 := fun e => by subst e; omega
          simp [updatePatchRoofRow, Function.update_of_ne hf7, Function.update_of_ne hf6,
            Function.update_of_ne hf5]
        · exact ⟨row, by rw [Finmap.lookup_insert_of_ne _ hax, hlk], fun _ _ => rfl⟩
    | cons y ys =>
      rcases y with ⟨bAddr, q⟩
      simp only [clipPatchListHeap]
      cases hlkX : h.lookup xAddr with
      | none => exact ih h hlk
      | some rowX =>
        cases hlkB : h.lookup bAddr with
        | none => exact ih h hlk
        | some rowB =>
          by_cases hax : a = xAddr
          · subst hax
            rw [hlkX] at hlk; cases hlk
            have hlk1 : (h.insert a (updatePatchRoofRow row (some (rowB 3)))).lookup a =
                some (updatePatchRoofRow row (some (rowB 3))) := by simp [Finmap.lookup_insert]
            obtain ⟨row', hlk', hpres'⟩ := ih _ hlk1
            refine ⟨row', hlk', fun f hf => ?_⟩
            rw [hpres' f hf]
            have hf7 : f ≠ 7 := fun e => by subst e; omega
            have hf6 : f ≠ 6 := fun e => by subst e; omega
            have hf5 : f ≠ 5 := fun e => by subst e; omega
            simp [updatePatchRoofRow, Function.update_of_ne hf7, Function.update_of_ne hf6,
              Function.update_of_ne hf5]
          · have hlk1 : (h.insert xAddr (updatePatchRoofRow rowX (some (rowB 3)))).lookup a = some row := by
              rw [Finmap.lookup_insert_of_ne _ hax, hlk]
            exact ih _ hlk1

def decodeEndpointProj (dec : Word → Option SymShortcut) (h : HeapFrame.Rows 10)
    (x : ℕ × TaggedPoint) : List SymRoofNode :=
  match h.lookup x.1 with
  | none => []
  | some row =>
      if row 5 = .scalar 1 then
        match dec (row 3) with
        | none => []
        | some s => [.projection x.2 s]
      else []

def decodeVertexNode (h : HeapFrame.Rows 10) (x : ℕ × TaggedPoint) : List SymRoofNode :=
  match h.lookup x.1 with
  | none => []
  | some row => if row 5 = .scalar 0 then [.original x.2] else []

def decodeEdgeNodes (dec : Word → Option SymShortcut) (h : HeapFrame.Rows 10)
    (x y : ℕ × TaggedPoint) : List SymRoofNode :=
  match h.lookup x.1 with
  | none => []
  | some row =>
      (dec (row 6)).toList.map (SymRoofNode.crossing x.2 y.2) ++
      (dec (row 7)).toList.map (SymRoofNode.crossing x.2 y.2)

def decodeClipEdges (dec : Word → Option SymShortcut) (h : HeapFrame.Rows 10) :
    List (ℕ × TaggedPoint) → List SymRoofNode
  | [] => []
  | [x] => decodeVertexNode h x
  | x :: y :: rest =>
      decodeVertexNode h x ++ decodeEdgeNodes dec h x y ++ decodeClipEdges dec h (y :: rest)

def decodeClipRoof (dec : Word → Option SymShortcut) (h : HeapFrame.Rows 10)
    (patch : List (ℕ × TaggedPoint)) : List SymRoofNode :=
  match patch with
  | [] => []
  | first :: _ =>
      decodeEndpointProj dec h first ++
      decodeClipEdges dec h patch ++
      (patch.getLast?).elim [] (decodeEndpointProj dec h)

private theorem clipPatchListHeap_singleton (h : HeapFrame.Rows 10) (a : ℕ) (p : TaggedPoint) :
    clipPatchListHeap h [(a, p)] =
      match h.lookup a with
      | none => h
      | some row => h.insert a (updatePatchRoofRow row none) := rfl

private theorem clipPatchListHeap_cons_cons (h : HeapFrame.Rows 10) (a b : ℕ) (p q : TaggedPoint)
    (rest : List (ℕ × TaggedPoint)) :
    clipPatchListHeap h ((a, p) :: (b, q) :: rest) =
      clipPatchListHeap
        (match h.lookup a, h.lookup b with
          | some row, some nextRow => h.insert a (updatePatchRoofRow row (some (nextRow 3)))
          | _, _ => h)
        ((b, q) :: rest) := rfl

private theorem clipPatchListHeap_lookup_field5 {h : HeapFrame.Rows 10}
    {patch : List (ℕ × TaggedPoint)} (hPatch : PatchListRows h (patchNextWord patch) patch)
    {a : ℕ} {p : TaggedPoint} {row : Fin 10 → Word}
    (hmem : (a, p) ∈ patch) (hlk : h.lookup a = some row) :
    ∃ row', (clipPatchListHeap h patch).lookup a = some row' ∧
      row' 3 = row 3 ∧ row' 5 = roofKindWord (row 3) := by
  induction patch generalizing h with
  | nil => cases hmem
  | cons x rest ih =>
    rcases x with ⟨xAddr, xp⟩
    obtain ⟨_, xRow, hxLk, _, _, _, hxNext, hRest, hnd⟩ := hPatch
    have hnd' := List.nodup_cons.mp hnd
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      rw [hxLk] at hlk; cases hlk
      rw [clipPatchListHeap_singleton, hxLk]
      refine ⟨updatePatchRoofRow row none, by simp [Finmap.lookup_insert], ?_, ?_⟩
      · simp [updatePatchRoofRow]
      · simp [updatePatchRoofRow]
    | cons y ys =>
      rcases y with ⟨bAddr, bq⟩
      rw [hxNext] at hRest
      have hRestCopy := hRest
      obtain ⟨_, bRow, hbLk, _, _, _, _, _, _⟩ := hRest
      rw [clipPatchListHeap_cons_cons, hxLk, hbLk]
      rcases List.mem_cons.mp hmem with hEq | hTail
      · rcases hEq with ⟨rfl, rfl⟩
        rw [hxLk] at hlk; cases hlk
        have hlkA : (clipPatchListHeap (h.insert a (updatePatchRoofRow row (some (bRow 3))))
            ((bAddr, bq) :: ys)).lookup a = some (updatePatchRoofRow row (some (bRow 3))) := by
          rw [clipPatchListHeap_lookup_not_mem _ _ hnd'.1, Finmap.lookup_insert]
        exact ⟨updatePatchRoofRow row (some (bRow 3)), hlkA, by simp [updatePatchRoofRow],
          by simp [updatePatchRoofRow]⟩
      · have hne : a ≠ xAddr := fun e => hnd'.1 (e ▸ List.mem_map.mpr ⟨(a, p), hTail, rfl⟩)
        have hRest1 : PatchListRows (h.insert xAddr (updatePatchRoofRow xRow (some (bRow 3))))
            (patchNextWord ((bAddr, bq) :: ys)) ((bAddr, bq) :: ys) :=
          patchListRows_of_updatePatchRoof hxLk (some (bRow 3)) hRestCopy
        have hlk1 : (h.insert xAddr (updatePatchRoofRow xRow (some (bRow 3)))).lookup a = some row := by
          rw [Finmap.lookup_insert_of_ne _ hne, hlk]
        exact ih hRest1 hTail hlk1

private theorem decodeEndpointProj_clip {dec : Word → Option SymShortcut}
    {h : HeapFrame.Rows 10} {patch : List (ℕ × TaggedPoint)}
    (hPatch : PatchListRows h (patchNextWord patch) patch)
    (hNil : dec .nil = none)
    (hNonNil : ∀ a p row, (a, p) ∈ patch → h.lookup a = some row → (dec (row 3) = none ↔ row 3 = .nil))
    {a : ℕ} {p : TaggedPoint} (hmem : (a, p) ∈ patch) :
    decodeEndpointProj dec (clipPatchListHeap h patch) (a, p) =
      endpointProjection ⟨p, (h.lookup a).bind (fun r => dec (r 3))⟩ := by
  have hEx : ∃ row, h.lookup a = some row := by
    clear hNonNil
    induction patch generalizing h with
    | nil => cases hmem
    | cons x rest ih =>
      obtain ⟨_, xRow, hxLk, _, _, _, hxNext, hRest, _⟩ := hPatch
      rcases List.mem_cons.mp hmem with rfl | hTail
      · exact ⟨xRow, hxLk⟩
      · exact ih (hxNext ▸ hRest) hTail
  obtain ⟨row, hlk⟩ := hEx
  obtain ⟨row', hlk', h3, h5⟩ := clipPatchListHeap_lookup_field5 hPatch hmem hlk
  simp only [decodeEndpointProj, hlk', h5, h3, endpointProjection, hlk, Option.bind_some]
  by_cases ho : row 3 = .nil
  · have h01 : Word.scalar (0 : ℝ) ≠ Word.scalar 1 := by simp
    simp [roofKindWord, ho, hNil, h01]
  · have hne : dec (row 3) ≠ none := fun e => ho ((hNonNil a p row hmem hlk).mp e)
    cases hd : dec (row 3) with
    | none => exact absurd hd hne
    | some s => simp [roofKindWord, ho]

private theorem decodeClipEdges_eq_clipEdgesSym {dec : Word → Option SymShortcut}
    {h : HeapFrame.Rows 10} {patch : List (ℕ × TaggedPoint)}
    (hPatch : PatchListRows h (patchNextWord patch) patch)
    (hNil : dec .nil = none)
    (hNonNil : ∀ a p row, (a, p) ∈ patch → h.lookup a = some row → (dec (row 3) = none ↔ row 3 = .nil))
    (hInj : ∀ a p b q rA rB, (a, p) ∈ patch → (b, q) ∈ patch →
      h.lookup a = some rA → h.lookup b = some rB → dec (rA 3) = dec (rB 3) → rA 3 = rB 3) :
    decodeClipEdges dec (clipPatchListHeap h patch) patch =
      clipEdgesSym (patch.map fun x => ⟨x.2, (h.lookup x.1).bind (fun r => dec (r 3))⟩) := by
  induction patch generalizing h with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨aAddr, p⟩
    obtain ⟨_, aRow, haLk, _, _, _, haNext, hRest, hnd⟩ := hPatch
    have hnd' := List.nodup_cons.mp hnd
    cases rest with
    | nil =>
      rw [clipPatchListHeap_singleton, haLk]
      change decodeVertexNode (h.insert aAddr (updatePatchRoofRow aRow none)) (aAddr, p) =
        vertexNode ⟨p, (h.lookup aAddr).bind (fun r => dec (r 3))⟩
      simp only [decodeVertexNode, Finmap.lookup_insert, vertexNode, haLk, Option.bind_some]
      by_cases ho : aRow 3 = .nil
      · simp [updatePatchRoofRow, roofKindWord, ho, hNil]
      · have hne : dec (aRow 3) ≠ none :=
          fun e => ho ((hNonNil aAddr p aRow List.mem_cons_self haLk).mp e)
        have h10 : Word.scalar (1 : ℝ) ≠ Word.scalar 0 := by simp
        cases hd : dec (aRow 3) with
        | none => exact absurd hd hne
        | some s => simp [updatePatchRoofRow, roofKindWord, ho, h10]
    | cons y ys =>
      rcases y with ⟨bAddr, q⟩
      rw [haNext] at hRest
      have hRestCopy := hRest
      obtain ⟨_, bRow, hbLk, _, _, _, _, _, _⟩ := hRest
      let h1 := h.insert aAddr (updatePatchRoofRow aRow (some (bRow 3)))
      have hClipEq : clipPatchListHeap h ((aAddr, p) :: (bAddr, q) :: ys) =
          clipPatchListHeap h1 ((bAddr, q) :: ys) := by
        rw [clipPatchListHeap_cons_cons, haLk, hbLk]
      have hLkA : (clipPatchListHeap h1 ((bAddr, q) :: ys)).lookup aAddr =
          some (updatePatchRoofRow aRow (some (bRow 3))) := by
        rw [clipPatchListHeap_lookup_not_mem _ _ hnd'.1]
        simp [h1, Finmap.lookup_insert]
      have hRest1 : PatchListRows h1 (patchNextWord ((bAddr, q) :: ys)) ((bAddr, q) :: ys) :=
        patchListRows_of_updatePatchRoof haLk (some (bRow 3)) hRestCopy
      have hLkTail : ∀ u v, (u, v) ∈ (bAddr, q) :: ys → h1.lookup u = h.lookup u := by
        intro u v huv
        have hne : u ≠ aAddr := fun e => hnd'.1 (e ▸ List.mem_map.mpr ⟨(u, v), huv, rfl⟩)
        exact Finmap.lookup_insert_of_ne _ hne
      have ihTail := ih hRest1
        (fun u v r huv hr => hNonNil u v r (List.mem_cons_of_mem _ huv) ((hLkTail u v huv).symm.trans hr))
        (fun u1 v1 u2 v2 r1 r2 h1m h2m hr1 hr2 heq =>
          hInj u1 v1 u2 v2 r1 r2 (List.mem_cons_of_mem _ h1m) (List.mem_cons_of_mem _ h2m)
            ((hLkTail u1 v1 h1m).symm.trans hr1) ((hLkTail u2 v2 h2m).symm.trans hr2) heq)
      have hMapEq : ((bAddr, q) :: ys).map (fun z => OwnedPoint.mk z.2 ((h1.lookup z.1).bind (fun r => dec (r 3)))) =
          ((bAddr, q) :: ys).map (fun z => OwnedPoint.mk z.2 ((h.lookup z.1).bind (fun r => dec (r 3)))) := by
        apply List.map_congr_left
        intro z hz
        rw [hLkTail z.1 z.2 hz]
      have hVert : decodeVertexNode (clipPatchListHeap h1 ((bAddr, q) :: ys)) (aAddr, p) =
          vertexNode ⟨p, dec (aRow 3)⟩ := by
        simp only [decodeVertexNode, hLkA, vertexNode]
        by_cases ho : aRow 3 = .nil
        · simp [updatePatchRoofRow, roofKindWord, ho, hNil]
        · have hne : dec (aRow 3) ≠ none :=
            fun e => ho ((hNonNil aAddr p aRow List.mem_cons_self haLk).mp e)
          have h10 : Word.scalar (1 : ℝ) ≠ Word.scalar 0 := by simp
          cases hd : dec (aRow 3) with
          | none => exact absurd hd hne
          | some s => simp [updatePatchRoofRow, roofKindWord, ho, h10]
      have hEdge : decodeEdgeNodes dec (clipPatchListHeap h1 ((bAddr, q) :: ys)) (aAddr, p) (bAddr, q) =
          edgeNodes ⟨p, dec (aRow 3)⟩ ⟨q, dec (bRow 3)⟩ := by
        simp only [decodeEdgeNodes, hLkA, edgeNodes]
        have hf6 : updatePatchRoofRow aRow (some (bRow 3)) 6 = edgeCross1Word (aRow 3) (bRow 3) := by
          simp [updatePatchRoofRow]
        have hf7 : updatePatchRoofRow aRow (some (bRow 3)) 7 = edgeCross2Word (aRow 3) (bRow 3) := by
          simp [updatePatchRoofRow]
        rw [hf6, hf7]
        by_cases hv : aRow 3 = .nil
        · have hdv : dec (aRow 3) = none := hv ▸ hNil
          by_cases hw : bRow 3 = .nil
          · have hdw : dec (bRow 3) = none := hw ▸ hNil
            simp [edgeCross1Word, edgeCross2Word, hv, hw, hNil]
          · have hne : dec (bRow 3) ≠ none :=
              fun e => hw ((hNonNil bAddr q bRow (List.mem_cons_of_mem _ List.mem_cons_self) hbLk).mp e)
            cases hdw : dec (bRow 3) with
            | none => exact absurd hdw hne
            | some sb => simp [edgeCross1Word, edgeCross2Word, hv, hdw, hNil]
        · have hnev : dec (aRow 3) ≠ none :=
            fun e => hv ((hNonNil aAddr p aRow List.mem_cons_self haLk).mp e)
          cases hdv : dec (aRow 3) with
          | none => exact absurd hdv hnev
          | some sa =>
            by_cases hw : bRow 3 = .nil
            · have hdw : dec (bRow 3) = none := hw ▸ hNil
              simp [edgeCross1Word, edgeCross2Word, hv, hw, hdv, hNil]
            · have hnew : dec (bRow 3) ≠ none :=
                fun e => hw ((hNonNil bAddr q bRow (List.mem_cons_of_mem _ List.mem_cons_self) hbLk).mp e)
              cases hdw : dec (bRow 3) with
              | none => exact absurd hdw hnew
              | some sb =>
                by_cases heq : aRow 3 = bRow 3
                · have hse : sa = sb := by
                    have h := hdv.symm.trans ((congrArg dec heq).trans hdw)
                    exact Option.some.inj h
                  simp [edgeCross1Word, edgeCross2Word, hw, heq, hse, hNil]
                · have hsne : sa ≠ sb := by
                    intro hse; apply heq
                    exact hInj aAddr p bAddr q aRow bRow List.mem_cons_self
                      (List.mem_cons_of_mem _ List.mem_cons_self) haLk hbLk (by rw [hdv, hdw, hse])
                  simp [edgeCross1Word, edgeCross2Word, hv, hw, heq, hsne, hdv, hdw]
      change decodeVertexNode (clipPatchListHeap h ((aAddr, p) :: (bAddr, q) :: ys)) (aAddr, p) ++
          decodeEdgeNodes dec (clipPatchListHeap h ((aAddr, p) :: (bAddr, q) :: ys)) (aAddr, p) (bAddr, q) ++
          decodeClipEdges dec (clipPatchListHeap h ((aAddr, p) :: (bAddr, q) :: ys)) ((bAddr, q) :: ys) =
        vertexNode ⟨p, (h.lookup aAddr).bind (fun r => dec (r 3))⟩ ++
          edgeNodes ⟨p, (h.lookup aAddr).bind (fun r => dec (r 3))⟩
            ⟨q, (h.lookup bAddr).bind (fun r => dec (r 3))⟩ ++
          clipEdgesSym (((bAddr, q) :: ys).map fun z => ⟨z.2, (h.lookup z.1).bind (fun r => dec (r 3))⟩)
      rw [hClipEq, haLk, hbLk, Option.bind_some, Option.bind_some, hVert, hEdge, ihTail, hMapEq]

theorem decodeClipRoof_eq_clipRoofSym {dec : Word → Option SymShortcut}
    {h : HeapFrame.Rows 10} {patch : List (ℕ × TaggedPoint)}
    (hPatch : PatchListRows h (patchNextWord patch) patch)
    (hNil : dec .nil = none)
    (hNonNil : ∀ a p row, (a, p) ∈ patch → h.lookup a = some row → (dec (row 3) = none ↔ row 3 = .nil))
    (hInj : ∀ a p b q rA rB, (a, p) ∈ patch → (b, q) ∈ patch →
      h.lookup a = some rA → h.lookup b = some rB → dec (rA 3) = dec (rB 3) → rA 3 = rB 3) :
    decodeClipRoof dec (clipPatchListHeap h patch) patch =
      clipRoofSym (patch.map fun x => ⟨x.2, (h.lookup x.1).bind (fun r => dec (r 3))⟩) := by
  cases patch with
  | nil => rfl
  | cons first rest =>
    simp only [decodeClipRoof, List.map_cons, clipRoofSym]
    have hFirst := decodeEndpointProj_clip hPatch hNil hNonNil (a := first.1) (p := first.2) List.mem_cons_self
    have hEdges := decodeClipEdges_eq_clipEdgesSym hPatch hNil hNonNil hInj
    have hLast : ((first :: rest).getLast?).elim [] (decodeEndpointProj dec (clipPatchListHeap h (first :: rest))) =
        (((first :: rest).map (fun x => OwnedPoint.mk x.2 ((h.lookup x.1).bind (fun r => dec (r 3))))).getLast?).elim
          [] endpointProjection := by
      have hne : first :: rest ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne, List.getLast?_map, List.getLast?_eq_some_getLast hne]
      simp only [Option.map_some, Option.elim_some]
      exact decodeEndpointProj_clip hPatch hNil hNonNil (List.getLast_mem hne)
    rw [hFirst, hEdges, hLast]
    simp

/-! ### Stage 4: Combined 3-stage `applyShortcutsRoutine` and end-to-end soundness -/

abbrev ApplyRegs : ℕ := MarkRegs + 3

def applyMarkEmbed : Fin MarkRegs ↪ Fin ApplyRegs where
  toFun := Fin.castAdd 3
  inj' := by intro a b h; exact Fin.castAdd_inj.mp h

def applyPatchHeadReg : Fin ApplyRegs := Fin.natAdd MarkRegs 0
def applyOldRoofReg : Fin ApplyRegs := Fin.natAdd MarkRegs 1
def applyRoofHdrReg : Fin ApplyRegs := Fin.natAdd MarkRegs 2

def applyClipIdx (r : Fin ClipRegs) : ℕ :=
  match r.val with
  | 0 => MarkRegs
  | 6 => MarkRegs + 2
  | 10 => MarkRegs + 1
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 7 => 5
  | 8 => 6
  | 9 => 7
  | 11 => 8
  | 12 => 9
  | _ => 10

theorem applyClipIdx_lt (r : Fin ClipRegs) : applyClipIdx r < ApplyRegs := by
  have hge := predRegs_orient_ge
  fin_cases r <;> simp only [applyClipIdx, ApplyRegs, MarkRegs] <;> omega

def applyClipEmbed : Fin ClipRegs ↪ Fin ApplyRegs where
  toFun r := ⟨applyClipIdx r, applyClipIdx_lt r⟩
  inj' := by
    have hge := predRegs_orient_ge
    intro a b h
    have hv : applyClipIdx a = applyClipIdx b := congrArg Fin.val h
    fin_cases a <;> fin_cases b <;> simp only [applyClipIdx, MarkRegs] at hv <;> first | rfl | omega

private theorem applyClipEmbed_patchHead : applyClipEmbed clipPatchHeadReg = applyPatchHeadReg := by
  apply Fin.ext; rfl

private theorem applyClipEmbed_roofHdr : applyClipEmbed clipRoofHdrReg = applyRoofHdrReg := by
  apply Fin.ext; rfl

private theorem applyClipEmbed_oldRoof : applyClipEmbed clipOldRoofReg = applyOldRoofReg := by
  apply Fin.ext; rfl

private theorem applyClipEmbed_ne_markReg (r : Fin ClipRegs) (i : Fin 11) :
    applyClipEmbed r ≠ applyMarkEmbed (markReg i) := by
  intro h
  have hv : applyClipIdx r = predRegs polyOrient + i.val := by
    simpa [applyClipEmbed, applyMarkEmbed, markReg_val] using congrArg Fin.val h
  have hge := predRegs_orient_ge
  have hi := i.isLt
  fin_cases r <;> simp only [applyClipIdx, MarkRegs] at hv <;> omega

private theorem markReg_ne {i j : Fin 11} (h : i ≠ j) : markReg i ≠ markReg j := by
  intro e
  apply h
  have hv := congrArg Fin.val e
  simp only [markReg_val] at hv
  exact Fin.ext (by omega)

private theorem applyMarkEmbed_ne_extra (r : Fin MarkRegs) (j : Fin 3) :
    applyMarkEmbed r ≠ Fin.natAdd MarkRegs j := by
  intro h
  have hv := congrArg Fin.val h
  simp [applyMarkEmbed] at hv
  omega

/-- Combined 3-stage physical shortcut-application routine at `F = 10`:
1. Stage 1 (`markPatchRoutine`): marks field 3 of every patch node using compiled `PerturbCmp.orientRoutine`
   and tracks whether `cand1` survived (`centerAliveReg`),
2. Stage 2 (`retireCenterRoutine`): physically `.release`s the center shortcut record if dead,
3. Stage 3 (`clipRoofRoutine`): physically `.release`s replaced roof records via `SymbolicClip.reclaimClipSym`,
   updates roof fields `5..7` across the marked patch matching `clipRoofSym`, and updates roof header pointers. -/
def applyShortcutsRoutine : Routine ApplyRegs 10 :=
  Routine.seq applyPatchHeadReg
    (Atom.assignment (.copy applyPatchHeadReg (applyMarkEmbed patchCurReg))).code
  (Routine.seq applyPatchHeadReg
    (RegisterMap.program markPatchRoutine applyMarkEmbed)
  (Routine.seq applyPatchHeadReg
    (RegisterMap.program retireCenterRoutine applyMarkEmbed)
    (RegisterMap.program clipRoofRoutine applyClipEmbed)))

def applyResultHeap (c0 c1 c2 : Option (ℕ × SymShortcut)) (oldRoofRows : List ℕ)
    (hdr : Option ℕ) (patch : List (ℕ × TaggedPoint)) (h : HeapFrame.Rows 10) :
    HeapFrame.Rows 10 :=
  let h1 := patchMarkedHeap c0 c1 c2 h patch
  let h2 := retireCenterHeap c1 (centerSurvived c0 c1 c2 patch) h1
  clipRoofHeap oldRoofRows hdr patch h2

def applyClock (patchLen oldRoofLen : ℕ) : ℕ :=
  1 + 1 +
  ((markInitClock + (patchLen * (markStepClock + 2) + 1)) + 1 +
  (retireCenterClock + 1 + clipRoofClock patchLen oldRoofLen))

def applyLinearConst : ℕ :=
  markStepClock + clipStepScript.cost + markInitClock + retireCenterClock +
  clipInitScript.cost + clipLoopInitScript.cost + clipHdrScript.cost + 40

theorem applyClock_linear (patchLen oldRoofLen : ℕ) (hOld : oldRoofLen ≤ 3 * (patchLen + 1)) :
    applyClock patchLen oldRoofLen ≤ applyLinearConst * (patchLen + 1) := by
  unfold applyClock applyLinearConst clipRoofClock
  have h1 : patchLen * (markStepClock + 2) ≤ (markStepClock + 2) * (patchLen + 1) := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  have h2 : patchLen * (clipStepScript.cost + 2) ≤ (clipStepScript.cost + 2) * (patchLen + 1) := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  nlinarith

theorem applyShortcutsRoutine_runs (s : Store ApplyRegs 10)
    (patch : List (ℕ × TaggedPoint)) (c0 c1 c2 : Option (ℕ × SymShortcut))
    (oldRoofRows : List ℕ) (hdr : Option ℕ)
    (hHead : s.reg applyPatchHeadReg = patchNextWord patch)
    (hOld : s.reg applyOldRoofReg = DCH.PointerMachine.Arena.front oldRoofRows .nil)
    (hHdr : match hdr with
      | none => s.reg applyRoofHdrReg = .nil
      | some hdrAddr => s.reg applyRoofHdrReg = .ptr hdrAddr ∧ hdrAddr ∈ s.heap ∧
          hdrAddr ∉ oldRoofRows ∧
          ∀ addr, retireCenterAddr c1 (centerSurvived c0 c1 c2 patch) = some addr → hdrAddr ≠ addr)
    (hc0 : CandStored s.heap (s.reg (applyMarkEmbed cand0Reg)) c0)
    (hc1 : CandStored s.heap (s.reg (applyMarkEmbed cand1Reg)) c1)
    (hc2 : CandStored s.heap (s.reg (applyMarkEmbed cand2Reg)) c2)
    (hPatch : PatchListRows s.heap (patchNextWord patch) patch)
    (hOldNd : oldRoofRows.Nodup)
    (hOldOwn : DCH.Unified.Merger.SymbolicClip.OwnershipRows s.heap oldRoofRows)
    (hPatchNotOld : ∀ a ∈ oldRoofRows, a ∉ patch.map Prod.fst)
    (hCenterNotPatch : ∀ addr, retireCenterAddr c1 (centerSurvived c0 c1 c2 patch) = some addr →
      addr ∉ patch.map Prod.fst)
    (hCenterNotOld : ∀ addr, retireCenterAddr c1 (centerSurvived c0 c1 c2 patch) = some addr →
      addr ∉ oldRoofRows) :
    ∃ t, applyShortcutsRoutine.Runs s t (applyClock patch.length oldRoofRows.length) s.size ∧
      t.heap = applyResultHeap c0 c1 c2 oldRoofRows hdr patch s.heap ∧
      t.heap.keys =
        (s.heap.keys \ (retireCenterAddr c1 (centerSurvived c0 c1 c2 patch)).toList.toFinset) \
          oldRoofRows.toFinset ∧
      t.reg (applyMarkEmbed centerAliveReg) =
        .scalar (if centerSurvived c0 c1 c2 patch then 1 else 0) ∧
      t.reg applyPatchHeadReg = patchNextWord patch ∧
      t.reg applyOldRoofReg = .nil ∧
      t.reg applyRoofHdrReg = s.reg applyRoofHdrReg ∧
      t.reg (applyMarkEmbed cand0Reg) = s.reg (applyMarkEmbed cand0Reg) ∧
      t.reg (applyMarkEmbed cand1Reg) = s.reg (applyMarkEmbed cand1Reg) ∧
      t.reg (applyMarkEmbed cand2Reg) = s.reg (applyMarkEmbed cand2Reg) := by
  -- Step 0: copy applyPatchHeadReg -> applyMarkEmbed patchCurReg
  let s1 := s.put (applyMarkEmbed patchCurReg) (s.reg applyPatchHeadReg)
  have hr0 : (Atom.assignment (.copy applyPatchHeadReg (applyMarkEmbed patchCurReg))).code.Runs s s1 1 s.size :=
    (Atom.sound (by simp [Atom.exec, Assignment.eval, s1])).1
  have hs1Heap : s1.heap = s.heap := rfl
  have hs1Extra (j : Fin 3) : s1.reg (Fin.natAdd MarkRegs j) = s.reg (Fin.natAdd MarkRegs j) :=
    Function.update_of_ne (Ne.symm (applyMarkEmbed_ne_extra patchCurReg j)) ..
  have hs1Mark {r : Fin MarkRegs} (hne : r ≠ patchCurReg) :
      s1.reg (applyMarkEmbed r) = s.reg (applyMarkEmbed r) :=
    Function.update_of_ne (fun e => hne (applyMarkEmbed.injective e)) ..
  -- Stage 1: markPatchRoutine embedded via applyMarkEmbed
  let m1 := RegisterMap.gather applyMarkEmbed s1
  have hm1Cur : m1.reg patchCurReg = patchNextWord patch := by
    change s1.reg (applyMarkEmbed patchCurReg) = patchNextWord patch
    simp [s1, Store.put, hHead]
  have hm1C0 : CandStored m1.heap (m1.reg cand0Reg) c0 := by
    change CandStored s.heap (s1.reg (applyMarkEmbed cand0Reg)) c0
    rw [hs1Mark (show cand0Reg ≠ patchCurReg from markReg_ne (by decide))]; exact hc0
  have hm1C1 : CandStored m1.heap (m1.reg cand1Reg) c1 := by
    change CandStored s.heap (s1.reg (applyMarkEmbed cand1Reg)) c1
    rw [hs1Mark (show cand1Reg ≠ patchCurReg from markReg_ne (by decide))]; exact hc1
  have hm1C2 : CandStored m1.heap (m1.reg cand2Reg) c2 := by
    change CandStored s.heap (s1.reg (applyMarkEmbed cand2Reg)) c2
    rw [hs1Mark (show cand2Reg ≠ patchCurReg from markReg_ne (by decide))]; exact hc2
  obtain ⟨m2, hmr1, hm2Heap, hm2Size, _, hm2Nil, _, hm2Alive, hm2C0, hm2C1, hm2C2⟩ :=
    markPatchRoutine_runs m1 patch c0 c1 c2 hm1Cur hm1C0 hm1C1 hm1C2 hPatch
  have hr1' := RegisterMap.runs markPatchRoutine applyMarkEmbed s1.reg hmr1
  rw [RegisterMap.store_gather] at hr1'
  let s2 := RegisterMap.store applyMarkEmbed s1.reg m2
  have hs2Heap : s2.heap = patchMarkedHeap c0 c1 c2 s.heap patch := hm2Heap
  have hs2Size : s2.size = s.size := hm2Size
  -- Stage 2: retireCenterRoutine embedded via applyMarkEmbed
  have hm2Cand1 : (fun opt : Option (ℕ × SymShortcut) => match opt with
      | none => m2.reg cand1Reg = .nil
      | some (addr, _) => m2.reg cand1Reg = .ptr addr ∧ addr ∈ m2.heap) c1 := by
    cases c1 with
    | none => exact hm2C1.trans hm1C1
    | some x =>
      rcases x with ⟨cAddr, sc⟩
      refine ⟨hm2C1.trans hm1C1.1, ?_⟩
      obtain ⟨prev, next, row, _, _, hlk, _⟩ := hm1C1.2
      rw [← Finmap.mem_keys, hm2Heap, patchMarkedHeap_keys]
      exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlk)
  obtain ⟨m3, hmr2, hm3Heap, hm3Keys, _, hm3Pres⟩ :=
    retireCenterRoutine_runs m2 c1 (centerSurvived c0 c1 c2 patch) hm2Alive hm2Nil hm2Cand1
  have hr2' := RegisterMap.runs retireCenterRoutine applyMarkEmbed s1.reg hmr2
  let s3 := RegisterMap.store applyMarkEmbed s1.reg m3
  have hs3Heap : s3.heap = retireCenterHeap c1 (centerSurvived c0 c1 c2 patch)
      (patchMarkedHeap c0 c1 c2 s.heap patch) := by
    change m3.heap = _
    rw [hm3Heap, hm2Heap]; rfl
  have hs3Keys : s3.heap.keys =
      s.heap.keys \ (retireCenterAddr c1 (centerSurvived c0 c1 c2 patch)).toList.toFinset := by
    change m3.heap.keys = _
    rw [hm3Keys, hm2Heap, patchMarkedHeap_keys]; rfl
  have hs3SizeLe : s3.size ≤ s.size := by
    change s3.heap.keys.card ≤ s.heap.keys.card
    rw [hs3Keys]; exact Finset.card_le_card Finset.sdiff_subset
  have hs3Extra (j : Fin 3) : s3.reg (Fin.natAdd MarkRegs j) = s.reg (Fin.natAdd MarkRegs j) := by
    change RegisterMap.words applyMarkEmbed s1.reg m3.reg (Fin.natAdd MarkRegs j) = _
    rw [RegisterMap.outside applyMarkEmbed s1.reg m3.reg (fun r => applyMarkEmbed_ne_extra r j)]
    exact hs1Extra j
  have hs3Mark (r : Fin MarkRegs) (hne : r ≠ tmpReg) :
      s3.reg (applyMarkEmbed r) = m2.reg r := by
    change RegisterMap.words applyMarkEmbed s1.reg m3.reg (applyMarkEmbed r) = _
    rw [RegisterMap.inside, hm3Pres r hne]
  -- Stage 3: clipRoofRoutine embedded via applyClipEmbed
  let c3 := RegisterMap.gather applyClipEmbed s3
  have hc3Head : c3.reg clipPatchHeadReg = patchNextWord patch := by
    change s3.reg (applyClipEmbed clipPatchHeadReg) = _
    rw [applyClipEmbed_patchHead]; exact (hs3Extra 0).trans hHead
  have hc3Old : c3.reg clipOldRoofReg = DCH.PointerMachine.Arena.front oldRoofRows .nil := by
    change s3.reg (applyClipEmbed clipOldRoofReg) = _
    rw [applyClipEmbed_oldRoof]; exact (hs3Extra 1).trans hOld
  have hc3HdrReg : c3.reg clipRoofHdrReg = s.reg applyRoofHdrReg := by
    change s3.reg (applyClipEmbed clipRoofHdrReg) = _
    rw [applyClipEmbed_roofHdr]; exact hs3Extra 2
  have hc3Hdr : (fun o : Option ℕ => match o with
      | none => c3.reg clipRoofHdrReg = .nil
      | some hdrAddr => c3.reg clipRoofHdrReg = .ptr hdrAddr ∧ hdrAddr ∈ c3.heap ∧ hdrAddr ∉ oldRoofRows) hdr := by
    cases hdr with
    | none => exact hc3HdrReg.trans hHdr
    | some hdrAddr =>
      obtain ⟨hp, hlive, hnotOld, hnotRet⟩ := hHdr
      refine ⟨hc3HdrReg.trans hp, ?_, hnotOld⟩
      change hdrAddr ∈ s3.heap
      rw [← Finmap.mem_keys, hs3Keys]
      refine Finset.mem_sdiff.mpr ⟨Finmap.mem_keys.mpr hlive, ?_⟩
      intro hmem
      cases hret : retireCenterAddr c1 (centerSurvived c0 c1 c2 patch) with
      | none => simp [hret] at hmem
      | some rAddr =>
        simp only [hret, Option.toList_some, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_insert, Finset.notMem_empty, or_false] at hmem
        exact hnotRet rAddr hret hmem
  have hc3Own : DCH.Unified.Merger.SymbolicClip.OwnershipRows c3.heap oldRoofRows := by
    change DCH.Unified.Merger.SymbolicClip.OwnershipRows s3.heap oldRoofRows
    rw [hs3Heap]
    exact retireCenterHeap_ownershipRows c1 (centerSurvived c0 c1 c2 patch)
      (patchMarkedHeap_ownershipRows c0 c1 c2 s.heap patch oldRoofRows hOldOwn) hCenterNotOld
  have hc3Patch : PatchListRows c3.heap (patchNextWord patch) patch := by
    change PatchListRows s3.heap (patchNextWord patch) patch
    rw [hs3Heap]
    exact retireCenterHeap_patchListRows c1 (centerSurvived c0 c1 c2 patch)
      (patchMarkedHeap_patchListRows c0 c1 c2 s.heap patch patch hPatch) hCenterNotPatch
  obtain ⟨c4, hcr3, hc4Heap, hc4Keys, hc4Head, _, hc4Old, hc4Hdr⟩ :=
    clipRoofRoutine_runs c3 patch oldRoofRows hdr hc3Head hc3Old hc3Hdr hOldNd hc3Own hc3Patch hPatchNotOld
  have hr3' := RegisterMap.runs clipRoofRoutine applyClipEmbed s3.reg hcr3
  rw [RegisterMap.store_gather] at hr3'
  let t := RegisterMap.store applyClipEmbed s3.reg c4
  have hall :=
    Routine.seq_runs applyPatchHeadReg hr0
    (Routine.seq_runs applyPatchHeadReg hr1'
    (Routine.seq_runs applyPatchHeadReg hr2' hr3'))
  have hpeak : max s.size (max m1.size (max m2.size c3.size)) ≤ s.size := by
    have hm1Sz : m1.size = s.size := rfl
    have hc3Sz : c3.size ≤ s.size := hs3SizeLe
    rw [hm1Sz, hm2Size]; omega
  have htMark (i : Fin 11) : t.reg (applyMarkEmbed (markReg i)) = s3.reg (applyMarkEmbed (markReg i)) :=
    RegisterMap.outside applyClipEmbed s3.reg c4.reg (fun r => applyClipEmbed_ne_markReg r i)
  refine ⟨t, hall.mono (by dsimp [applyClock]; omega) hpeak, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change c4.heap = _; rw [hc4Heap]; exact congrArg (clipRoofHeap oldRoofRows hdr patch) hs3Heap
  · change c4.heap.keys = _; rw [hc4Keys]; exact congrArg (· \ oldRoofRows.toFinset) hs3Keys
  · change t.reg (applyMarkEmbed (markReg 4)) = _
    rw [htMark 4, show s3.reg (applyMarkEmbed (markReg 4)) = m2.reg centerAliveReg from
      hs3Mark centerAliveReg (show centerAliveReg ≠ tmpReg from markReg_ne (by decide)), hm2Alive]
  · rw [← applyClipEmbed_patchHead]; change RegisterMap.words applyClipEmbed s3.reg c4.reg _ = _
    rw [RegisterMap.inside, hc4Head]
  · rw [← applyClipEmbed_oldRoof]; change RegisterMap.words applyClipEmbed s3.reg c4.reg _ = _
    rw [RegisterMap.inside, hc4Old]
  · rw [← applyClipEmbed_roofHdr]; change RegisterMap.words applyClipEmbed s3.reg c4.reg _ = _
    rw [RegisterMap.inside, hc4Hdr]
    change s3.reg (applyClipEmbed clipRoofHdrReg) = _
    rw [applyClipEmbed_roofHdr]; exact hs3Extra 2
  · change t.reg (applyMarkEmbed (markReg 1)) = _
    rw [htMark 1, show s3.reg (applyMarkEmbed (markReg 1)) = m2.reg cand0Reg from
      hs3Mark cand0Reg (show cand0Reg ≠ tmpReg from markReg_ne (by decide)), hm2C0]
    change s1.reg (applyMarkEmbed cand0Reg) = _
    exact hs1Mark (show cand0Reg ≠ patchCurReg from markReg_ne (by decide))
  · change t.reg (applyMarkEmbed (markReg 2)) = _
    rw [htMark 2, show s3.reg (applyMarkEmbed (markReg 2)) = m2.reg cand1Reg from
      hs3Mark cand1Reg (show cand1Reg ≠ tmpReg from markReg_ne (by decide)), hm2C1]
    change s1.reg (applyMarkEmbed cand1Reg) = _
    exact hs1Mark (show cand1Reg ≠ patchCurReg from markReg_ne (by decide))
  · change t.reg (applyMarkEmbed (markReg 3)) = _
    rw [htMark 3, show s3.reg (applyMarkEmbed (markReg 3)) = m2.reg cand2Reg from
      hs3Mark cand2Reg (show cand2Reg ≠ tmpReg from markReg_ne (by decide)), hm2C2]
    change s1.reg (applyMarkEmbed cand2Reg) = _
    exact hs1Mark (show cand2Reg ≠ patchCurReg from markReg_ne (by decide))

/-! ### Geometric agreement with `DCH.Merger.ApplyShortcuts.apply` and `apply_correct` -/

def SymShortcut.MatchesAt (t : Params) (s : SymShortcut) (k : Shortcut) : Prop :=
  k.left = s.a.eval t ∧ k.right = s.b.eval t

def CandMatchesAt (t : Params) (addrOf : Shortcut → ℕ)
    (cand : Option (ℕ × SymShortcut)) (opt : Option Shortcut) : Prop :=
  match cand, opt with
  | none, none => True
  | some (addr, sc), some k => addr = addrOf k ∧ sc.MatchesAt t k
  | _, _ => False

def decodeShortcutWord (H : Finset Shortcut) (addrOf : Shortcut → ℕ) (w : Word) :
    Option Shortcut :=
  if h : ∃ k ∈ H, w = .ptr (addrOf k) then some h.choose else none

def decodeMarkedPatch (t : Params) (decodeOwner : Word → Option Shortcut)
    (h : HeapFrame.Rows 10) (patch : List (ℕ × TaggedPoint)) :
    List DCH.Merger.Overlay.MarkedVertex :=
  patch.map fun x =>
    ⟨x.2.eval t, (h.lookup x.1).bind (fun row => decodeOwner (row 3))⟩

theorem decodeShortcutWord_nil (H : Finset Shortcut) (addrOf : Shortcut → ℕ) :
    decodeShortcutWord H addrOf .nil = none := by
  unfold decodeShortcutWord
  have h : ¬ ∃ k ∈ H, Word.nil = Word.ptr (addrOf k) := by rintro ⟨_, _, h⟩; cases h
  simp

theorem decodeShortcutWord_ptr {H : Finset Shortcut} {addrOf : Shortcut → ℕ}
    (hInj : ∀ k₁ ∈ H, ∀ k₂ ∈ H, addrOf k₁ = addrOf k₂ → k₁ = k₂)
    {k : Shortcut} (hk : k ∈ H) :
    decodeShortcutWord H addrOf (.ptr (addrOf k)) = some k := by
  unfold decodeShortcutWord
  have hex : ∃ k' ∈ H, Word.ptr (addrOf k) = Word.ptr (addrOf k') := ⟨k, hk, rfl⟩
  rw [dite_eq_left hex]
  have hspec := hex.choose_spec
  congr 1
  exact hInj hex.choose hspec.1 k hk (Word.ptr.inj hspec.2).symm

theorem orientReal_pos_iff_height_lt (k : Shortcut) (p : Point) :
    0 < orientReal k.left k.right p ↔ k.height p.1 < p.2 := by
  have hdx : 0 < k.right.1 - k.left.1 := sub_pos.mpr k.ordered
  have hne : k.right.1 - k.left.1 ≠ 0 := ne_of_gt hdx
  have heq : orientReal k.left k.right p = (k.right.1 - k.left.1) * (p.2 - k.height p.1) := by
    simp only [orientReal, Shortcut.height, edgeSlope]
    field_simp [hne]
    ring
  rw [heq, mul_pos_iff_of_pos_left hdx, sub_pos]

theorem strictlyAbove_eq_decide_at {t : Params} {v : TaggedPoint} {s : SymShortcut}
    {k : Shortcut} (hmatch : s.MatchesAt t k)
    (hsign : HasSign (decidePred polyOrient ![s.a, s.b, v])
      (orientReal (s.a.eval t) (s.b.eval t) (v.eval t))) :
    strictlyAbove v s = decide (k.height (v.eval t).1 < (v.eval t).2) := by
  rw [← hmatch.1, ← hmatch.2] at hsign
  cases hd : decidePred polyOrient ![s.a, s.b, v] with
  | lt =>
    have hlt : orientReal k.left k.right (v.eval t) < 0 := by simpa [hd, HasSign] using hsign
    have hnot : ¬ k.height (v.eval t).1 < (v.eval t).2 :=
      fun h => (lt_asymm hlt ((orientReal_pos_iff_height_lt k _).mpr h))
    simp [strictlyAbove, hd, hnot]
  | eq =>
    have heq : orientReal k.left k.right (v.eval t) = 0 := by simpa [hd, HasSign] using hsign
    have hnot : ¬ k.height (v.eval t).1 < (v.eval t).2 :=
      fun h => (ne_of_gt ((orientReal_pos_iff_height_lt k _).mpr h)) heq
    simp [strictlyAbove, hd, hnot]
  | gt =>
    have hgt : 0 < orientReal k.left k.right (v.eval t) := by simpa [hd, HasSign] using hsign
    have hlt : k.height (v.eval t).1 < (v.eval t).2 := (orientReal_pos_iff_height_lt k _).mp hgt
    simp [strictlyAbove, hd, hlt]

private theorem find?_forall₂_eq {α β : Type*} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    {xs : List α} {ys : List β} (hrel : List.Forall₂ R xs ys)
    (hpred : ∀ a b, R a b → p a = q b) :
    Option.Rel R (xs.find? p) (ys.find? q) := by
  induction hrel with
  | nil => exact Option.Rel.none
  | @cons a b xs ys hab hrest ih =>
    simp only [List.find?_cons]
    rw [hpred a b hab]
    cases q b with
    | true => exact Option.Rel.some hab
    | false => exact ih

private theorem forall₂_append {α β : Type*} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h1 : List.Forall₂ R xs₁ ys₁) (h2 : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact List.Forall₂.cons hab ih

private theorem cand_toList_forall₂ {t : Params} {addrOf : Shortcut → ℕ}
    {cand : Option (ℕ × SymShortcut)} {opt : Option Shortcut}
    (h : CandMatchesAt t addrOf cand opt) :
    List.Forall₂ (fun (x : ℕ × SymShortcut) (k : Shortcut) => x.1 = addrOf k ∧ x.2.MatchesAt t k)
      cand.toList opt.toList := by
  cases cand <;> cases opt
  · exact List.Forall₂.nil
  · exact False.elim h
  · exact False.elim h
  · exact List.Forall₂.cons h List.Forall₂.nil

theorem expectedOwnerWord_agrees_at {t : Params} {addrOf : Shortcut → ℕ}
    {v : DCH.Merger.SpliceView} {a : v.AnchorOwners}
    {c0 c1 c2 : Option (ℕ × SymShortcut)} {p : TaggedPoint}
    (h0 : CandMatchesAt t addrOf c0 a.left)
    (h1 : CandMatchesAt t addrOf c1 a.center)
    (h2 : CandMatchesAt t addrOf c2 a.right)
    (hSign : ∀ x ∈ c0.toList ++ c1.toList ++ c2.toList,
      HasSign (decidePred polyOrient ![x.2.a, x.2.b, p])
        (orientReal (x.2.a.eval t) (x.2.b.eval t) (p.eval t))) :
    expectedOwnerWord c0 c1 c2 p =
      ((a.mark (p.eval t)).owner).elim .nil (fun k => .ptr (addrOf k)) := by
  have hbase : List.Forall₂
      (fun (x : ℕ × SymShortcut) (k : Shortcut) => x.1 = addrOf k ∧ x.2.MatchesAt t k)
      (c0.toList ++ c1.toList ++ c2.toList) a.candidates :=
    forall₂_append (forall₂_append (cand_toList_forall₂ h0) (cand_toList_forall₂ h1))
      (cand_toList_forall₂ h2)
  have hrel : List.Forall₂
      (fun (x : ℕ × SymShortcut) (k : Shortcut) =>
        x ∈ c0.toList ++ c1.toList ++ c2.toList ∧ x.1 = addrOf k ∧ x.2.MatchesAt t k)
      (c0.toList ++ c1.toList ++ c2.toList) a.candidates := by
    have haux : ∀ {xs : List (ℕ × SymShortcut)} {ys : List Shortcut} {L : List (ℕ × SymShortcut)},
        List.Forall₂ (fun x k => x.1 = addrOf k ∧ x.2.MatchesAt t k) xs ys →
        (∀ x ∈ xs, x ∈ L) →
        List.Forall₂ (fun x k => x ∈ L ∧ x.1 = addrOf k ∧ x.2.MatchesAt t k) xs ys := by
      intro xs ys L hr hsub
      induction hr with
      | nil => exact List.Forall₂.nil
      | @cons x k xs' ys' hxk _ ih =>
        exact List.Forall₂.cons ⟨hsub x List.mem_cons_self, hxk⟩
          (ih fun z hz => hsub z (List.mem_cons_of_mem _ hz))
    exact haux hbase (fun _ hx => hx)
  have hfind := find?_forall₂_eq hrel (p := fun x => strictlyAbove p x.2)
    (q := fun k => decide (k.height (p.eval t).1 < (p.eval t).2))
    (fun x k hxk => by
      have h := strictlyAbove_eq_decide_at hxk.2.2 (hSign x hxk.1)
      apply Bool.eq_iff_iff.mpr
      rw [h, decide_eq_true_eq])
  cases h1' : (c0.toList ++ c1.toList ++ c2.toList).find? (fun x => strictlyAbove p x.2) with
  | none =>
    rw [h1'] at hfind
    cases h2' : a.candidates.find? (fun k => decide (k.height (p.eval t).1 < (p.eval t).2)) with
    | none =>
      have h2'' : (a.mark (p.eval t)).owner = none := by
        change a.candidates.find? _ = none
        convert h2' using 2
      rw [expectedOwnerWord, h1', h2'']; rfl
    | some _ => rw [h2'] at hfind; cases hfind
  | some x =>
    rw [h1'] at hfind
    cases h2' : a.candidates.find? (fun k => decide (k.height (p.eval t).1 < (p.eval t).2)) with
    | none => rw [h2'] at hfind; cases hfind
    | some k =>
      rw [h2'] at hfind
      cases hfind with
      | some hxk =>
        have h2'' : (a.mark (p.eval t)).owner = some k := by
          change a.candidates.find? _ = some k
          convert h2' using 2
        rw [expectedOwnerWord, h1', h2'', Option.elim_some, Option.elim_some, hxk.2.1]

theorem retireCenterAddr_agrees_at {t : Params} {addrOf : Shortcut → ℕ}
    {S T U : Finset Point} {H : Finset Shortcut}
    (c : DCH.Merger.ApplyShortcuts.Cursor) (L : List Point)
    (rep : DCH.Merger.ApplyShortcuts.Rep S T H c.chain)
    (edit : (c.view L).Valid T U) (shrinks : upperClosure U ⊆ upperClosure T)
    (hInj : ∀ k₁ ∈ H, ∀ k₂ ∈ H, addrOf k₁ = addrOf k₂ → k₁ = k₂)
    {patch : List (ℕ × TaggedPoint)} {c0 c1 c2 : Option (ℕ × SymShortcut)}
    (hPatchPts : patch.map (fun x => x.2.eval t) = (c.view L).patch)
    (h0 : CandMatchesAt t addrOf c0 (c.owners L).left)
    (h1 : CandMatchesAt t addrOf c1 (c.owners L).center)
    (h2 : CandMatchesAt t addrOf c2 (c.owners L).right)
    (hSign : ∀ x ∈ c0.toList ++ c1.toList ++ c2.toList, ∀ y ∈ patch,
      HasSign (decidePred polyOrient ![x.2.a, x.2.b, y.2])
        (orientReal (x.2.a.eval t) (x.2.b.eval t) (y.2.eval t))) :
    retireCenterAddr c1 (centerSurvived c0 c1 c2 patch) =
      (DCH.Merger.ApplyShortcuts.apply c L).discard.map addrOf := by
  let a := c.owners L
  have hOwned : a.Correct H := c.correct L rep
  cases hCenter : a.center with
  | none =>
    rw [hCenter] at h1
    cases c1 with
    | none => simp [retireCenterAddr, DCH.Merger.ApplyShortcuts.apply, DCH.Merger.SpliceView.AnchorOwners.retire, a, hCenter]
    | some _ => exact False.elim h1
  | some kc =>
    have h1Orig : CandMatchesAt t addrOf c1 a.center := h1
    rw [hCenter] at h1
    cases c1 with
    | none => exact False.elim h1
    | some xc =>
      rcases xc with ⟨cAddr, sc⟩
      obtain ⟨rfl, hsc⟩ := h1
      have hkcH : kc ∈ H := ((hOwned.2.1 kc).mp hCenter).1
      have hAny : patch.any (fun y => expectedOwnerWord c0 (some (addrOf kc, sc)) c2 y.2 == .ptr (addrOf kc)) =
          (c.view L).patch.any (fun q => decide (kc.height q.1 < q.2)) := by
        rw [← hPatchPts, List.any_map]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, Function.comp_apply, beq_iff_eq, decide_eq_true_eq]
        constructor
        · rintro ⟨y, hy, hEq⟩
          have hyPatch : y.2.eval t ∈ (c.view L).patch :=
            hPatchPts ▸ List.mem_map.mpr ⟨y, hy, rfl⟩
          have hExp := expectedOwnerWord_agrees_at (t := t) (addrOf := addrOf) (a := a)
            h0 h1Orig h2 (fun x hx => hSign x hx y hy)
          have hValid := a.mark_valid hOwned edit shrinks rep.separate (y.2.eval t) hyPatch
          rw [hExp] at hEq
          cases hmk : (a.mark (y.2.eval t)).owner with
          | none => simp [hmk] at hEq
          | some k =>
            rw [hmk] at hEq
            have hkInfo := (hValid k).mp hmk
            have hkeq : k = kc := hInj k hkInfo.1 kc hkcH (Word.ptr.inj hEq)
            exact ⟨y, hy, hkeq ▸ hkInfo.2⟩
        · rintro ⟨y, hy, hlt⟩
          have hyPatch : y.2.eval t ∈ (c.view L).patch :=
            hPatchPts ▸ List.mem_map.mpr ⟨y, hy, rfl⟩
          have hExp := expectedOwnerWord_agrees_at (t := t) (addrOf := addrOf) (a := a)
            h0 h1Orig h2 (fun x hx => hSign x hx y hy)
          have hValid := a.mark_valid hOwned edit shrinks rep.separate (y.2.eval t) hyPatch
          have hmk : (a.mark (y.2.eval t)).owner = some kc := (hValid kc).mpr ⟨hkcH, hlt⟩
          exact ⟨y, hy, by rw [hExp, hmk]; rfl⟩
      simp only [retireCenterAddr, centerSurvived, hAny, DCH.Merger.ApplyShortcuts.apply,
        DCH.Merger.SpliceView.AnchorOwners.retire, a, hCenter, Option.filter_some]
      cases (c.view L).patch.any (fun q => decide (kc.height q.1 < q.2)) <;> simp

theorem applyResultHeap_decodeMarkedPatch_at {t : Params} {addrOf : Shortcut → ℕ}
    {S T U : Finset Point} {H : Finset Shortcut}
    (c : DCH.Merger.ApplyShortcuts.Cursor) (L : List Point)
    (rep : DCH.Merger.ApplyShortcuts.Rep S T H c.chain)
    (edit : (c.view L).Valid T U) (shrinks : upperClosure U ⊆ upperClosure T)
    (hInj : ∀ k₁ ∈ H, ∀ k₂ ∈ H, addrOf k₁ = addrOf k₂ → k₁ = k₂)
    {h : HeapFrame.Rows 10} {patch : List (ℕ × TaggedPoint)}
    {c0 c1 c2 : Option (ℕ × SymShortcut)} {oldRoofRows : List ℕ} {hdr : Option ℕ}
    (hPatch : PatchListRows h (patchNextWord patch) patch)
    (hPatchPts : patch.map (fun x => x.2.eval t) = (c.view L).patch)
    (h0 : CandMatchesAt t addrOf c0 (c.owners L).left)
    (h1 : CandMatchesAt t addrOf c1 (c.owners L).center)
    (h2 : CandMatchesAt t addrOf c2 (c.owners L).right)
    (hSign : ∀ x ∈ c0.toList ++ c1.toList ++ c2.toList, ∀ y ∈ patch,
      HasSign (decidePred polyOrient ![x.2.a, x.2.b, y.2])
        (orientReal (x.2.a.eval t) (x.2.b.eval t) (y.2.eval t)))
    (hPatchNotOld : ∀ a ∈ oldRoofRows, a ∉ patch.map Prod.fst)
    (hCenterNotPatch : ∀ addr, retireCenterAddr c1 (centerSurvived c0 c1 c2 patch) = some addr →
      addr ∉ patch.map Prod.fst)
    (hHdrNotPatch : ∀ hdrAddr, hdr = some hdrAddr → hdrAddr ∉ patch.map Prod.fst) :
    decodeMarkedPatch t (decodeShortcutWord H addrOf)
        (applyResultHeap c0 c1 c2 oldRoofRows hdr patch h) patch =
      (DCH.Merger.ApplyShortcuts.apply c L).window := by
  let a := c.owners L
  have hOwned : a.Correct H := c.correct L rep
  have hNd : (patch.map Prod.fst).Nodup := by
    cases patch with
    | nil => simp
    | cons x xs =>
      obtain ⟨_, _, _, _, _, _, _, _, hnd⟩ := hPatch
      exact hnd
  have hLive : ∀ x ∈ patch, ∃ row, h.lookup x.1 = some row := by
    clear hPatchPts hSign hPatchNotOld hCenterNotPatch hHdrNotPatch hNd
    induction patch generalizing h with
    | nil => intro x hx; cases hx
    | cons y ys ih =>
      intro x hx
      obtain ⟨_, yRow, hyLk, _, _, _, hyNext, hRest, _⟩ := hPatch
      rcases List.mem_cons.mp hx with rfl | hTail
      · exact ⟨yRow, hyLk⟩
      · exact ih (hyNext ▸ hRest) x hTail
  change (patch.map fun x => DCH.Merger.Overlay.MarkedVertex.mk (x.2.eval t)
      (((applyResultHeap c0 c1 c2 oldRoofRows hdr patch h).lookup x.1).bind
        (fun row => decodeShortcutWord H addrOf (row 3)))) =
    (c.view L).patch.map a.mark
  rw [← hPatchPts, List.map_map]
  apply List.map_congr_left
  intro y hy
  simp only [Function.comp_apply]
  obtain ⟨yRow, hyLk⟩ := hLive y hy
  have hyPatch : y.2.eval t ∈ (c.view L).patch := hPatchPts ▸ List.mem_map.mpr ⟨y, hy, rfl⟩
  -- Lookup of y.1 through all 3 stages preserves field 3 = expectedOwnerWord c0 c1 c2 y.2:
  have h1Lk : (patchMarkedHeap c0 c1 c2 h patch).lookup y.1 =
      some (Function.update yRow 3 (expectedOwnerWord c0 c1 c2 y.2)) :=
    patchMarkedHeap_lookup_mem c0 c1 c2 h patch hNd hy hyLk
  have h2Lk : (retireCenterHeap c1 (centerSurvived c0 c1 c2 patch)
      (patchMarkedHeap c0 c1 c2 h patch)).lookup y.1 =
      some (Function.update yRow 3 (expectedOwnerWord c0 c1 c2 y.2)) := by
    cases c1 with
    | none => exact h1Lk
    | some xc =>
      cases hal : centerSurvived c0 (some xc) c2 patch with
      | true => exact h1Lk
      | false =>
        have hnot := hCenterNotPatch xc.1 (by simp [retireCenterAddr, hal])
        have hne : y.1 ≠ xc.1 := fun e => hnot (e ▸ List.mem_map.mpr ⟨y, hy, rfl⟩)
        exact (Finmap.lookup_erase_ne hne).trans h1Lk
  have h3aLk : (DCH.PointerMachine.Arena.clearedRows
      (retireCenterHeap c1 (centerSurvived c0 c1 c2 patch) (patchMarkedHeap c0 c1 c2 h patch))
      oldRoofRows).lookup y.1 =
      some (Function.update yRow 3 (expectedOwnerWord c0 c1 c2 y.2)) := by
    have hnot : y.1 ∉ oldRoofRows := fun hmem =>
      hPatchNotOld y.1 hmem (List.mem_map.mpr ⟨y, hy, rfl⟩)
    rw [clearedRows_lookup_of_not_mem hnot, h2Lk]
  obtain ⟨r3b, h3bLk, h3bLow⟩ := clipPatchListHeap_preserves_low _ patch h3aLk
  have h3Lk : (applyResultHeap c0 c1 c2 oldRoofRows hdr patch h).lookup y.1 = some r3b := by
    unfold applyResultHeap clipRoofHeap updateRoofHeaderHeap
    dsimp only
    cases hdr with
    | none => exact h3bLk
    | some hdrAddr =>
      have hnot := hHdrNotPatch hdrAddr rfl
      have hne : y.1 ≠ hdrAddr := fun e => hnot (e ▸ List.mem_map.mpr ⟨y, hy, rfl⟩)
      dsimp only
      cases hlkH : (clipPatchListHeap _ patch).lookup hdrAddr with
      | none => exact h3bLk
      | some _ => exact (Finmap.lookup_insert_of_ne _ hne).trans h3bLk
  have hField3 : r3b 3 = expectedOwnerWord c0 c1 c2 y.2 := by
    rw [h3bLow (3 : Fin 10) (by decide)]
    exact Function.update_self (3 : Fin 10) (expectedOwnerWord c0 c1 c2 y.2) yRow
  have hExp := expectedOwnerWord_agrees_at (t := t) (addrOf := addrOf) (a := a)
    h0 h1 h2 (fun x hx => hSign x hx y hy)
  have hValid := a.mark_valid hOwned edit shrinks rep.separate (y.2.eval t) hyPatch
  rw [h3Lk, Option.bind_some, hField3, hExp]
  congr 1
  cases hmk : (a.mark (y.2.eval t)).owner with
  | none =>
    rw [Option.elim_none, decodeShortcutWord_nil]
    exact hmk.symm
  | some k =>
    have hkH : k ∈ H := ((hValid k).mp hmk).1
    rw [Option.elim_some, decodeShortcutWord_ptr hInj hkH]
    exact hmk.symm

/-- End-to-end physical and geometric soundness at a fixed parameter `t : Params`,
connecting `applyShortcutsRoutine` directly to `DCH.Merger.ApplyShortcuts.apply`
and `DCH.Merger.ApplyShortcuts.apply_correct`. -/
theorem applyShortcutsRoutine_sound_at (t : Params) (s : Store ApplyRegs 10)
    (patch : List (ℕ × TaggedPoint)) (c0 c1 c2 : Option (ℕ × SymShortcut))
    (oldRoofRows : List ℕ) (hdr : Option ℕ)
    {S T U : Finset Point} {H : Finset Shortcut}
    (c : DCH.Merger.ApplyShortcuts.Cursor) (L : List Point) (addrOf : Shortcut → ℕ)
    (rep : DCH.Merger.ApplyShortcuts.Rep S T H c.chain)
    (edit : (c.view L).Valid T U) (shrinks : upperClosure U ⊆ upperClosure T)
    (hInj : ∀ k₁ ∈ H, ∀ k₂ ∈ H, addrOf k₁ = addrOf k₂ → k₁ = k₂)
    (hPatchPts : patch.map (fun x => x.2.eval t) = (c.view L).patch)
    (h0 : CandMatchesAt t addrOf c0 (c.owners L).left)
    (h1 : CandMatchesAt t addrOf c1 (c.owners L).center)
    (h2 : CandMatchesAt t addrOf c2 (c.owners L).right)
    (hSign : ∀ x ∈ c0.toList ++ c1.toList ++ c2.toList, ∀ y ∈ patch,
      HasSign (decidePred polyOrient ![x.2.a, x.2.b, y.2])
        (orientReal (x.2.a.eval t) (x.2.b.eval t) (y.2.eval t)))
    (hHead : s.reg applyPatchHeadReg = patchNextWord patch)
    (hOld : s.reg applyOldRoofReg = DCH.PointerMachine.Arena.front oldRoofRows .nil)
    (hHdr : match hdr with
      | none => s.reg applyRoofHdrReg = Word.nil
      | some hdrAddr => s.reg applyRoofHdrReg = Word.ptr hdrAddr ∧ hdrAddr ∈ s.heap ∧
          hdrAddr ∉ oldRoofRows ∧ hdrAddr ∉ patch.map Prod.fst ∧
          ∀ addr sc, c1 = some (addr, sc) → hdrAddr ≠ addr)
    (hc0 : CandStored s.heap (s.reg (applyMarkEmbed cand0Reg)) c0)
    (hc1 : CandStored s.heap (s.reg (applyMarkEmbed cand1Reg)) c1)
    (hc2 : CandStored s.heap (s.reg (applyMarkEmbed cand2Reg)) c2)
    (hPatch : PatchListRows s.heap (patchNextWord patch) patch)
    (hOldNd : oldRoofRows.Nodup)
    (hOldOwn : DCH.Unified.Merger.SymbolicClip.OwnershipRows s.heap oldRoofRows)
    (hPatchNotOld : ∀ a ∈ oldRoofRows, a ∉ patch.map Prod.fst)
    (hCenterNotPatch : ∀ addr sc, c1 = some (addr, sc) → addr ∉ patch.map Prod.fst)
    (hCenterNotOld : ∀ addr sc, c1 = some (addr, sc) → addr ∉ oldRoofRows) :
    let out := DCH.Merger.ApplyShortcuts.apply c L
    let K := DCH.Merger.SpliceView.retain H out.discard
    ∃ outStore,
      applyShortcutsRoutine.Runs s outStore (applyClock patch.length oldRoofRows.length) s.size ∧
      outStore.heap = applyResultHeap c0 c1 c2 oldRoofRows hdr patch s.heap ∧
      outStore.heap.keys =
        (s.heap.keys \ (out.discard.map addrOf).toList.toFinset) \ oldRoofRows.toFinset ∧
      decodeMarkedPatch t (decodeShortcutWord H addrOf) outStore.heap patch = out.window ∧
      (DCH.Scan.build
        (DCH.Merger.Overlay.allCutSamples
          (decodeMarkedPatch t (decodeShortcutWord H addrOf) outStore.heap patch))).1 = out.roof ∧
      DCH.Merger.ApplyShortcuts.Rep S U K out.chain ∧
      (∀ k, k ∈ K ↔ k ∈ H ∧ k.effective U) ∧
      clippedRegion (upperClosure U) K = clippedRegion (upperClosure U) H ∧
      (∀ p : Point, (c.view L).Outside p.1 →
        (p ∈ frontier (clippedRegion (upperClosure U) K) ↔
          p ∈ frontier (clippedRegion (upperClosure T) H))) ∧
      (∀ x, DCH.Merger.Overlay.Spans (c.view L).patch x →
        DCH.Merger.Overlay.roof out.roof x =
          DCH.Merger.Overlay.roof (UpperChain (DCH.Merger.Overlay.discretize U K)) x) ∧
      out.visits ≤ 15 * (L.length + 2) + 4 ∧
      out.before = c.before ∧ out.after = c.after := by
  have hHdrRun : (fun o : Option ℕ => match o with
      | none => s.reg applyRoofHdrReg = Word.nil
      | some hdrAddr => s.reg applyRoofHdrReg = Word.ptr hdrAddr ∧ hdrAddr ∈ s.heap ∧
          hdrAddr ∉ oldRoofRows ∧
          ∀ addr, retireCenterAddr c1 (centerSurvived c0 c1 c2 patch) = some addr → hdrAddr ≠ addr) hdr := by
    cases hdr with
    | none => exact hHdr
    | some hdrAddr =>
      obtain ⟨hp, hl, hno, _, hnc⟩ := hHdr
      refine ⟨hp, hl, hno, fun addr hret => ?_⟩
      cases c1 with
      | none => simp [retireCenterAddr] at hret
      | some xc =>
        cases hcs : centerSurvived c0 (some xc) c2 patch with
        | true => simp [retireCenterAddr, hcs] at hret
        | false =>
          simp only [retireCenterAddr, hcs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hret
          subst hret; exact hnc xc.1 xc.2 rfl
  have hCNotPatch : ∀ addr, retireCenterAddr c1 (centerSurvived c0 c1 c2 patch) = some addr →
      addr ∉ patch.map Prod.fst := by
    intro addr hret
    cases c1 with
    | none => simp [retireCenterAddr] at hret
    | some xc =>
      cases hcs : centerSurvived c0 (some xc) c2 patch with
      | true => simp [retireCenterAddr, hcs] at hret
      | false =>
        simp only [retireCenterAddr, hcs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hret
        subst hret; exact hCenterNotPatch xc.1 xc.2 rfl
  have hCNotOld : ∀ addr, retireCenterAddr c1 (centerSurvived c0 c1 c2 patch) = some addr →
      addr ∉ oldRoofRows := by
    intro addr hret
    cases c1 with
    | none => simp [retireCenterAddr] at hret
    | some xc =>
      cases hcs : centerSurvived c0 (some xc) c2 patch with
      | true => simp [retireCenterAddr, hcs] at hret
      | false =>
        simp only [retireCenterAddr, hcs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hret
        subst hret; exact hCenterNotOld xc.1 xc.2 rfl
  have hHdrNotPatch : ∀ hdrAddr, hdr = some hdrAddr → hdrAddr ∉ patch.map Prod.fst := by
    intro hdrAddr heq; subst heq; exact hHdr.2.2.2.1
  obtain ⟨outStore, hRun, hHeap, hKeys, _⟩ :=
    applyShortcutsRoutine_runs s patch c0 c1 c2 oldRoofRows hdr hHead hOld hHdrRun
      hc0 hc1 hc2 hPatch hOldNd hOldOwn hPatchNotOld hCNotPatch hCNotOld
  have hRet := retireCenterAddr_agrees_at c L rep edit shrinks hInj hPatchPts h0 h1 h2 hSign
  have hWin := applyResultHeap_decodeMarkedPatch_at c L rep edit shrinks hInj hPatch hPatchPts
    h0 h1 h2 hSign hPatchNotOld hCNotPatch hHdrNotPatch
  have hCorrect := DCH.Merger.ApplyShortcuts.apply_correct c L rep edit shrinks
  refine ⟨outStore, hRun, hHeap, ?_, ?_, ?_,
    hCorrect.1, hCorrect.2.1, hCorrect.2.2.1, hCorrect.2.2.2.1, hCorrect.2.2.2.2.1,
    hCorrect.2.2.2.2.2.1, hCorrect.2.2.2.2.2.2.1, hCorrect.2.2.2.2.2.2.2⟩
  · rw [hKeys, hRet]
  · rw [hHeap]; exact hWin
  · rw [hHeap, hWin]; rfl

/-- End-to-end eventual soundness over `PerturbCmp.levels` (zero ultrafilters):
one parameter-independent physical execution of `applyShortcutsRoutine` runs in
`applyClock patch.length oldRoofRows.length` steps (`O(patch.length)` when
`oldRoofRows.length ≤ 3 * (patch.length + 1)`), peak space `s.size`, zero leaked
rows (hardware `.release` for any dead center shortcut and all replaced roof rows),
and `∀ᶠ t in PerturbCmp.levels` agrees with `DCH.Merger.ApplyShortcuts.apply`
and satisfies every geometric invariant of `DCH.Merger.ApplyShortcuts.apply_correct`. -/
theorem applyShortcutsRoutine_sound (U₀ : Finset Point) (s : Store ApplyRegs 10)
    (patch : List (ℕ × TaggedPoint)) (c0 c1 c2 : Option (ℕ × SymShortcut))
    (oldRoofRows : List ℕ) (hdr : Option ℕ)
    (hPoolPatch : ∀ y ∈ patch, y.2 ∈ activePool U₀)
    (hPoolCands : ∀ x ∈ c0.toList ++ c1.toList ++ c2.toList,
      x.2.a ∈ activePool U₀ ∧ x.2.b ∈ activePool U₀)
    (hHead : s.reg applyPatchHeadReg = patchNextWord patch)
    (hOld : s.reg applyOldRoofReg = DCH.PointerMachine.Arena.front oldRoofRows .nil)
    (hHdr : match hdr with
      | none => s.reg applyRoofHdrReg = .nil
      | some hdrAddr => s.reg applyRoofHdrReg = .ptr hdrAddr ∧ hdrAddr ∈ s.heap ∧
          hdrAddr ∉ oldRoofRows ∧ hdrAddr ∉ patch.map Prod.fst ∧
          ∀ addr sc, c1 = some (addr, sc) → hdrAddr ≠ addr)
    (hc0 : CandStored s.heap (s.reg (applyMarkEmbed cand0Reg)) c0)
    (hc1 : CandStored s.heap (s.reg (applyMarkEmbed cand1Reg)) c1)
    (hc2 : CandStored s.heap (s.reg (applyMarkEmbed cand2Reg)) c2)
    (hPatch : PatchListRows s.heap (patchNextWord patch) patch)
    (hOldNd : oldRoofRows.Nodup)
    (hOldOwn : DCH.Unified.Merger.SymbolicClip.OwnershipRows s.heap oldRoofRows)
    (hPatchNotOld : ∀ a ∈ oldRoofRows, a ∉ patch.map Prod.fst)
    (hCenterNotPatch : ∀ addr sc, c1 = some (addr, sc) → addr ∉ patch.map Prod.fst)
    (hCenterNotOld : ∀ addr sc, c1 = some (addr, sc) → addr ∉ oldRoofRows)
    (hOldBound : oldRoofRows.length ≤ 3 * (patch.length + 1)) :
    ∃ outStore,
      applyShortcutsRoutine.Runs s outStore (applyLinearConst * (patch.length + 1)) s.size ∧
      outStore.heap = applyResultHeap c0 c1 c2 oldRoofRows hdr patch s.heap ∧
      ∀ᶠ t in PerturbCmp.levels,
        ∀ (S T U : Finset Point) (H : Finset Shortcut)
          (c : DCH.Merger.ApplyShortcuts.Cursor) (L : List Point) (addrOf : Shortcut → ℕ),
          DCH.Merger.ApplyShortcuts.Rep S T H c.chain →
          (c.view L).Valid T U →
          upperClosure U ⊆ upperClosure T →
          (∀ k₁ ∈ H, ∀ k₂ ∈ H, addrOf k₁ = addrOf k₂ → k₁ = k₂) →
          patch.map (fun x => x.2.eval t) = (c.view L).patch →
          CandMatchesAt t addrOf c0 (c.owners L).left →
          CandMatchesAt t addrOf c1 (c.owners L).center →
          CandMatchesAt t addrOf c2 (c.owners L).right →
          let out := DCH.Merger.ApplyShortcuts.apply c L
          let K := DCH.Merger.SpliceView.retain H out.discard
          outStore.heap.keys =
            (s.heap.keys \ (out.discard.map addrOf).toList.toFinset) \ oldRoofRows.toFinset ∧
          decodeMarkedPatch t (decodeShortcutWord H addrOf) outStore.heap patch = out.window ∧
          (DCH.Scan.build
            (DCH.Merger.Overlay.allCutSamples
              (decodeMarkedPatch t (decodeShortcutWord H addrOf) outStore.heap patch))).1 = out.roof ∧
          DCH.Merger.ApplyShortcuts.Rep S U K out.chain ∧
          (∀ k, k ∈ K ↔ k ∈ H ∧ k.effective U) ∧
          clippedRegion (upperClosure U) K = clippedRegion (upperClosure U) H ∧
          (∀ p : Point, (c.view L).Outside p.1 →
            (p ∈ frontier (clippedRegion (upperClosure U) K) ↔
              p ∈ frontier (clippedRegion (upperClosure T) H))) ∧
          (∀ x, DCH.Merger.Overlay.Spans (c.view L).patch x →
            DCH.Merger.Overlay.roof out.roof x =
              DCH.Merger.Overlay.roof (UpperChain (DCH.Merger.Overlay.discretize U K)) x) ∧
          out.visits ≤ 15 * (L.length + 2) + 4 ∧
          out.before = c.before ∧ out.after = c.after := by
  have hHdrRun : (fun o : Option ℕ => match o with
      | none => s.reg applyRoofHdrReg = Word.nil
      | some hdrAddr => s.reg applyRoofHdrReg = Word.ptr hdrAddr ∧ hdrAddr ∈ s.heap ∧
          hdrAddr ∉ oldRoofRows ∧
          ∀ addr, retireCenterAddr c1 (centerSurvived c0 c1 c2 patch) = some addr → hdrAddr ≠ addr) hdr := by
    cases hdr with
    | none => exact hHdr
    | some hdrAddr =>
      obtain ⟨hp, hl, hno, _, hnc⟩ := hHdr
      refine ⟨hp, hl, hno, fun addr hret => ?_⟩
      cases c1 with
      | none => simp [retireCenterAddr] at hret
      | some xc =>
        cases hcs : centerSurvived c0 (some xc) c2 patch with
        | true => simp [retireCenterAddr, hcs] at hret
        | false =>
          simp only [retireCenterAddr, hcs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hret
          subst hret; exact hnc xc.1 xc.2 rfl
  have hCNotPatch : ∀ addr, retireCenterAddr c1 (centerSurvived c0 c1 c2 patch) = some addr →
      addr ∉ patch.map Prod.fst := by
    intro addr hret
    cases c1 with
    | none => simp [retireCenterAddr] at hret
    | some xc =>
      cases hcs : centerSurvived c0 (some xc) c2 patch with
      | true => simp [retireCenterAddr, hcs] at hret
      | false =>
        simp only [retireCenterAddr, hcs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hret
        subst hret; exact hCenterNotPatch xc.1 xc.2 rfl
  have hCNotOld : ∀ addr, retireCenterAddr c1 (centerSurvived c0 c1 c2 patch) = some addr →
      addr ∉ oldRoofRows := by
    intro addr hret
    cases c1 with
    | none => simp [retireCenterAddr] at hret
    | some xc =>
      cases hcs : centerSurvived c0 (some xc) c2 patch with
      | true => simp [retireCenterAddr, hcs] at hret
      | false =>
        simp only [retireCenterAddr, hcs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hret
        subst hret; exact hCenterNotOld xc.1 xc.2 rfl
  have hHdrNotPatch : ∀ hdrAddr, hdr = some hdrAddr → hdrAddr ∉ patch.map Prod.fst := by
    intro hdrAddr heq; subst heq; exact hHdr.2.2.2.1
  obtain ⟨outStore, hRun, hHeap, hKeys, _⟩ :=
    applyShortcutsRoutine_runs s patch c0 c1 c2 oldRoofRows hdr hHead hOld hHdrRun
      hc0 hc1 hc2 hPatch hOldNd hOldOwn hPatchNotOld hCNotPatch hCNotOld
  refine ⟨outStore, hRun.mono (applyClock_linear patch.length oldRoofRows.length hOldBound) le_rfl, hHeap, ?_⟩
  filter_upwards [symOrient_agrees U₀] with t hOrient
  intro S T U H c L addrOf rep edit shrinks hInj hPatchPts h0 h1 h2
  have hSign : ∀ x ∈ c0.toList ++ c1.toList ++ c2.toList, ∀ y ∈ patch,
      HasSign (decidePred polyOrient ![x.2.a, x.2.b, y.2])
        (orientReal (x.2.a.eval t) (x.2.b.eval t) (y.2.eval t)) := by
    intro x hx y hy
    exact hOrient x.2.a (hPoolCands x hx).1 x.2.b (hPoolCands x hx).2 y.2 (hPoolPatch y hy)
  have hRet := retireCenterAddr_agrees_at c L rep edit shrinks hInj hPatchPts h0 h1 h2 hSign
  have hWin := applyResultHeap_decodeMarkedPatch_at c L rep edit shrinks hInj hPatch hPatchPts
    h0 h1 h2 hSign hPatchNotOld hCNotPatch hHdrNotPatch
  have hCorrect := DCH.Merger.ApplyShortcuts.apply_correct c L rep edit shrinks
  refine ⟨by rw [hKeys, hRet], by rw [hHeap]; exact hWin, by rw [hHeap, hWin]; rfl,
    hCorrect.1, hCorrect.2.1, hCorrect.2.2.1, hCorrect.2.2.2.1, hCorrect.2.2.2.2.1,
    hCorrect.2.2.2.2.2.1, hCorrect.2.2.2.2.2.2.1, hCorrect.2.2.2.2.2.2.2⟩

end DCH.Unified.Merger.SymbolicApply

end
