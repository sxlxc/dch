module
public import DCH.Unified.Merger.SpineFront.PostFront
public import DCH.Unified.Merger.DisjointCoreBack.Endpoint
import Mathlib.Tactic

/-! Scalar one in field 7 denotes a deeply hidden point. A complete
logical graph assigns every hidden point its cut, while the physical heap
only stores the pointer at the first and last points of a hidden run. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}


def Deep (x : Data) (i : ℕ) :=
  ∃ d pre p v q tail, x.lane d = pre ++ p::v::q::tail ∧ v.addr = i ∧
    p.shortcut ≠ none ∧ v.shortcut ≠ none ∧ q.shortcut ≠ none ∧
    p.shortcut = v.shortcut ∧ q.shortcut = v.shortcut

def compress (D : ℕ → Prop) (i : ℕ) (row : Row) : Row :=
  if D i then Function.update row 7 (.scalar 1) else row

structure Packed (D : ℕ → Prop) (h g : Heap) : Prop where
  lookup : ∀ i, g.lookup i = (h.lookup i).map (compress D i)

abbrev Compressed (x : Data) (h g : Heap) := Packed (Deep x) h g

variable {D E : ℕ → Prop} {x : Data} {row : Row} {k : Fin 10} {w : Word}

theorem Deep.loc (m : Deep x i) : ∃ v ∈ x.all, v.addr = i ∧ v.shortcut ≠ none := by
  obtain ⟨d,pre,p,v,q,tail,eq,addr,_,mark,_⟩ := m
  exact ⟨v,by cases d <;> simp [Data.all,eq],addr,mark⟩

theorem Deep.addr (m : Deep x i) : i ∈ x.all.map Loc.addr := by
  obtain ⟨_,m,eq,_⟩ := m.loc
  exact List.mem_map.mpr ⟨_,m,eq⟩

theorem deep_false (nd : (x.all.map Loc.addr).Nodup) (m : v ∈ x.all)
    (clear : v.shortcut = none) : ¬Deep x v.addr := by
  intro bad
  obtain ⟨_,p,eq,ne⟩ := bad.loc
  exact ne ((List.inj_on_of_nodup_map nd p m eq).symm ▸ clear)

theorem compress_other (n : k ≠ 7) : compress D i row k = row k := by
  unfold compress
  split <;> simp [n]

theorem compress_mark (d : D i) : compress D i row 7 = .scalar 1 := by
  simp [compress,d]

theorem compress_keep (d : ¬D i) : compress D i row = row := by
  exact ite_eq_right d

namespace Packed

theorem mem (a : Packed D h g) : i ∈ g ↔ i ∈ h := by
  rw [Finmap.mem_iff,Finmap.mem_iff,a.lookup]
  cases h.lookup i <;> simp

theorem keys (a : Packed D h g) : g.keys = h.keys := by
  ext
  rw [Finmap.mem_keys,Finmap.mem_keys,a.mem]

theorem read (a : Packed D h g) (rd : h.lookup i = some row) :
    g.lookup i = some (compress D i row) := by rw [a.lookup,rd];rfl

theorem keep (a : Packed D h g) (off : ¬D i) : g.lookup i = h.lookup i := by
  rw [a.lookup]
  cases h.lookup i <;> simp [compress,off]

theorem outside (a : Packed (Deep x) h g) (off : i ∉ x.all.map Loc.addr) :
    g.lookup i = h.lookup i := a.keep (fun n => off n.addr)

theorem unique (a : Packed D h g) (b : Packed D h f) : g = f :=
  Finmap.ext_lookup fun _ => (a.lookup _).trans (b.lookup _).symm

theorem exists_heap (D : ℕ → Prop) (h : Heap) : ∃ g, Packed D h g := by
  have covered (s : Finset ℕ) :
      ∃ g : Heap, ∀ i, g.lookup i = if i ∈ s then (h.lookup i).map (compress D i) else none := by
    induction s using Finset.induction_on with
    | empty => exact ⟨∅,fun _ => by simp⟩
    | @insert i s _ ih =>
      obtain ⟨g,good⟩ := ih
      cases rd : h.lookup i with
      | none =>
        refine ⟨g,fun j => ?_⟩
        by_cases e : j = i
        · subst j;simp [good,rd]
        simp [good,e]
      | some row =>
        refine ⟨g.insert i (compress D i row),fun j => ?_⟩
        by_cases e : j = i
        · subst j;simp [rd]
        rw [Finmap.lookup_insert_of_ne _ e,good]
        simp [e]
  obtain ⟨g,p⟩ := covered h.keys
  refine ⟨g,⟨fun i => ?_⟩⟩
  rw [p]
  split
  · rfl
  next off => rw [Finmap.lookup_eq_none.mpr (mt Finmap.mem_keys.mpr off)];rfl

theorem change (a : Packed D h g) (agree : ∀ i ∈ h, D i ↔ E i) : Packed E h g := by
  refine ⟨fun i => ?_⟩
  rw [a.lookup]
  cases rd : h.lookup i with
  | none => rfl
  | some row => simp [compress,agree i (Finmap.mem_of_lookup_eq_some rd)]

theorem erase (a : Packed D h g) (i : ℕ) : Packed D (h.erase i) (g.erase i) := by
  refine ⟨fun j => ?_⟩
  by_cases eq : j = i
  · subst j;simp
  rw [Finmap.lookup_erase_ne eq,Finmap.lookup_erase_ne eq,a.lookup]

theorem insert (a : Packed D h g) (i : ℕ) (row : Row) :
    Packed D (h.insert i row) (g.insert i (compress D i row)) := by
  refine ⟨fun j => ?_⟩
  by_cases eq : j = i
  · subst j;simp
  rw [Finmap.lookup_insert_of_ne _ eq,Finmap.lookup_insert_of_ne _ eq,a.lookup]

theorem merge {h' g' : Heap} (a : Packed D h g) (b : Packed D h' g') :
    Packed D (h ∪ h') (g ∪ g') := by
  refine ⟨fun i => ?_⟩
  by_cases m : i ∈ h
  · rw [Finmap.lookup_union_left m,Finmap.lookup_union_left (a.mem.mpr m),a.lookup]
  rw [Finmap.lookup_union_right m,Finmap.lookup_union_right (mt a.mem.mp m),b.lookup]

theorem update (a : Packed D h g) (o : Option ℕ) (k : Fin 10) (w : Word)
    (ok : ∀ i, o = some i → D i → k ≠ 7) :
    Packed D (updField h o k w) (updField g o k w) := by
  cases o with
  | none => exact a
  | some i =>
    cases rd : h.lookup i with
    | none => simpa [updField,a.lookup,rd] using a
    | some row =>
      have eq : compress D i (Function.update row k w) =
          Function.update (compress D i row) k w := by
        by_cases m : D i
        · simp only [compress,ite_eq_left m]
          funext j
          by_cases e : j = k
          · simp [e,ok i rfl m]
          simp [Function.update_apply,e]
        simp [compress,m]
      simpa [updField,a.read rd,rd,eq] using a.insert i (Function.update row k w)

end Packed

end DCH.Unified.Merger.PhysMergerFinal.Finish
