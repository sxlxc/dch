module

public import DCH.Columns.TreeEraseModel
public import DCH.Columns.TreeInsert
import all Batteries.Recycling.RBTree.Basic
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! Native deletion at a scalar key, including unsuccessful searches.
The program reuses the original search path, releases the removed row
and restores the remaining tree and the caller's payload table. -/
@[expose] public section
noncomputable section
namespace DCH.Columns.TreeMachine
open RBTree RBNode RBColor PointerMachine Merger.Physical.BridgeCode
open scoped Classical

def deletion : Routine 16 4 := .seq 0 (beginInsert.code 0) (.seq 0 descent
  (.seq 0 cutSlot (.seq 0 eraseReturn ((paint black).code 0))))

def deletionRate := beginInsert.cost+descentBody.cost+2*spliceRate+eraseBody.cost+(mark 4).cost+(paint black).cost+40

def erased (t : Tree) (k : ℝ) (key : Word → ℝ) :=
  let z := locate key k t []
  painted black (eraseRecover z.2 z.1.isBlack (withoutRoot z.1))

theorem erased_names (t : Tree) (k : ℝ) (key : Word → ℝ) : names (erased t k key)⊆names t := by
  let z := locate key k t []
  have own : stackNames z.2∪names z.1=names t := by
    simpa only [stackNames,Finset.empty_union] using locate_names key k t []
  unfold erased
  rw [(paint_rewrite black _).keys,eraseRecover_names,←own]
  exact Finset.union_subset_union (Finset.Subset.refl _) (names_withoutRoot _)

theorem contents_erased (read : Word → α) (key : α → ℝ) (k : ℝ) (t : Tree) :
    contents read (erased t k (key ∘ read))=(contents read t).erase (fun a => compare k (key a)) := by
  have eq := erase_path read key k t []
  have painted_ (v : Tree) : contents read (painted black v)=(contents read v).setBlack := by cases v <;> rfl
  exact (painted_ _).trans (congrArg RBNode.setBlack eq)

private theorem mem_del {α : Type*} (cut : α → Ordering) (x : α) (t : RBNode α) :
    x∈(t.del cut).toList → x∈t.toList := by
  induction t with
  | nil => simp [RBNode.del]
  | node c l v r il ir =>
    cases cmp : cut v <;> cases cl : l.isBlack <;> cases cr : r.isBlack <;>
      simp only [RBNode.del,cmp,cl,cr,toList_node,balLeft_toList,balRight_toList,Columns.Tree.mem_append_tree,List.mem_append,List.mem_cons] <;> tauto

theorem references_erased {ids : Finset ℕ} {t : Tree} (h : References ids t) (k : ℝ) (key : Word → ℝ) :
    References ids (erased t k key) := by
  let P := fun w : Word => ∃ i∈ids,w=.ptr i
  have equiv (a : Tree) : References ids a ↔ (contents id a).All P := by
    induction a with
    | nil => rfl
    | node c l v r il ir =>
      change (P v.data ∧ References ids l ∧ References ids r) ↔
        (P v.data ∧ (contents id l).All P ∧ (contents id r).All P)
      rw [←il,←ir]
  apply (equiv _).mpr
  rw [show contents id (erased t k key)=(contents id t).erase (fun a => compare k (key a)) from contents_erased id key k t]
  apply All_def.mpr
  intro v hv
  have hm := RBNode.mem_toList.mpr hv
  simp only [RBNode.erase,setBlack_toList] at hm
  exact All_def.mp ((equiv t).mp h) v (RBNode.mem_toList.mp (mem_del _ _ _ hm))

theorem locate_focus_depth (key : Word → ℝ) (k : ℝ) (t : Tree) (fs : List Crumb) :
    (locate key k t fs).1.depth≤t.depth := by
  induction t generalizing fs with
  | nil => rfl
  | node c l v r il ir =>
    simp only [locate]
    split
    · rfl
    split
    · exact (il _).trans (by simp [depth];omega)
    · exact (ir _).trans (by simp [depth];omega)

/-- Register zero holds the root and register six holds the key. The
result is immediately usable for subsequent lookups, updates and deletes. -/
theorem deletion_runs {key : Word → ℝ} {ids t} (s : Mem) (k : ℝ) (index : Index key ids s.heap t)
    (ptr : s.reg 0=root t) (input : s.reg 6=.scalar k) :
    ∃ u,deletion.Runs s u (deletionRate*(t.depth+1)) s.size ∧ u.reg 0=root (erased t k key) ∧
      Index key ids u.heap (erased t k key) ∧ Outside s.heap u.heap (names t) := by
  let a := initialized s t
  let z := locate key k t []
  obtain ⟨m,down,search⟩ := descent_runs a t [] k key ids index.table index.references index.disjoint
    index.stored index.separate (by simp [stackNames]) .nil ptr input rfl rfl
  have zip : Zipper m z.1 z.2 := ⟨search.root,search.tree,search.separate,search.frames,search.apart⟩
  obtain ⟨b,cut,sub,bit,zero,inside⟩ := cutSlot_runs m z.1 z.2 zip (search.saved 15 (by decide) (by decide) (by decide))
  let raw := eraseRecover z.2 z.1.isBlack (withoutRoot z.1)
  obtain ⟨w,up,top,asc⟩ := eraseReturn_runs b z.2 (withoutRoot z.1) z.1.isBlack sub bit zero
  have recolor := paint_rewrite black raw
  obtain ⟨u,finish,head,tree,_,frame⟩ := recolor.exec w top.stored top.separate top.ptr
  have own : stackNames z.2∪names z.1=names t := by
    simpa only [stackNames,Finset.empty_union] using locate_names key k t []
  have subNames : stackNames z.2∪names (withoutRoot z.1)⊆names t := own ▸ Finset.union_subset_union (Finset.Subset.refl _) (names_withoutRoot _)
  have rawNames : names raw⊆names t := (eraseRecover_names ..) ▸ subNames
  have keeps : Outside s.heap u.heap (names t) := by
    intro i hi
    exact (frame i (fun h => hi (rawNames h))).trans ((asc i (fun h => hi (subNames h))).trans
      ((inside i (fun h => hi (own ▸ Finset.mem_union_right _ h))).trans (search.frame i hi)))
  refine ⟨u,?_,head,⟨tree,recolor.separate top.separate,?_,references_erased index.references k key,?_⟩,keeps⟩
  · have run := Routine.seq_runs 0 (beginInsert.sound 0 (begin_exec s t index.stored ptr)).1 (Routine.seq_runs 0 down
      (Routine.seq_runs 0 cut (Routine.seq_runs 0 up ((paint black).sound 0 finish).1)))
    apply run.mono
    · have ca := Nat.mul_le_mul_left (2*spliceRate+20) (Nat.add_le_add_right (locate_focus_depth key k t []) 1)
      have length : z.2.length≤t.depth := by simpa using locate_depth key k t []
      have cb := Nat.mul_le_mul_left (eraseBody.cost+2) length
      change (2*spliceRate+20)*(z.1.depth+1)≤_ at ca
      unfold deletionRate
      nlinarith [Nat.zero_le ((beginInsert.cost+(mark 4).cost+(paint black).cost+8)*t.depth)]
    · have msize : m.size=s.size := search.size
      have sz := cut.output_size
      have sz' := up.output_size
      change max s.size (max s.size (max m.size (max b.size w.size)))≤s.size
      omega
  · intro i hi
    obtain ⟨row,rd,first⟩ := index.table i hi
    exact ⟨row,(keeps i (Finset.disjoint_left.mp index.disjoint hi)).trans rd,first⟩
  · exact index.disjoint.mono_right (recolor.keys ▸ rawNames)

end DCH.Columns.TreeMachine
