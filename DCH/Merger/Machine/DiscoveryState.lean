module

public import DCH.Merger.Machine.DiscoveryEntry
import Mathlib.Tactic

/-! Transfer the original directory and coincidence records through
caller marshalling, temporary argument storage and the discovery pass.
The packet order is derived from public replacement legality. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Discovery
open PointerMachine FingerTree.Code SourceSplice Alignment Register Creation
open scoped Classical

theorem increasing {I : Inputs} {d : Bool} {p : Point} {xs : List Cell} (legal : I.Legal)
    (edit : LegalReplace I d p (xs.map Cell.point)) (gone : p∉xs.map Cell.point) : Increasing xs := by
  obtain ⟨v,valid,_,_,_,eq⟩ := edit.splice_view legal gone
  have strict := valid.after.increasing
  simp only [SpliceView.newList,List.pairwise_append] at strict
  have ordered : v.fresh.Pairwise (fun p q => p.1<q.1) := strict.1.1.2.1
  rw [eq] at ordered
  exact (List.pairwise_map (f:=Cell.point) (R:=fun a b : Point => a.1<b.1)).mp ordered

theorem Entry.copySmall {h k : Storage} {d dir p y a flag} (e : Entry h d dir p y a flag)
    (keep : ∀ i f w, f≠5 → f≠6 → FingerTree.Code.read h i f=some w → FingerTree.Code.read k i f=some w) :
    Entry k d dir p y a flag := by
  have coords (z : Cell) (data : Base h z) : Base k z := by
    obtain ⟨r,lk,x,y⟩ := data
    obtain ⟨t,lt,b⟩ := fetch (keep z.base 0 (.scalar z.point.1) (by decide) (by decide) (by simp [FingerTree.Code.read,lk,x]))
    have other := keep z.base 1 (.scalar z.point.2) (by decide) (by decide) (by simp [FingerTree.Code.read,lk,y])
    exact ⟨t,lt,b,by simpa [FingerTree.Code.read,lt] using other⟩
  exact ⟨⟨⟨keep _ _ _ (by decide) (by decide) e.valid.primary,
    fun b => keep _ _ _ (by cases b <;> decide) (by cases b <;> decide) (e.valid.shell b)⟩,e.valid.owned,
    fun b z hz => ⟨(e.valid.rows b z hz).1,keep _ _ _ (by decide) (by decide) (e.valid.rows b z hz).2.1,
      coords z (e.valid.rows b z hz).2.2⟩⟩,keep _ _ _ (by decide) (by decide) e.backlink,
    keep _ _ _ (by decide) (by decide) e.parent,keep _ _ _ (by decide) (by decide) e.marked⟩

theorem stash_patch (h : Storage) (dir handle : ℕ) (head_ : Word) : Patch h (stash h dir handle head_) [dir] :=
  ⟨fun i f w sm rd => (unchanged h dir handle head_ i f (.inr (by rcases sm with rfl|rfl <;> decide))).trans rd,
    fun i _ rd => (unchanged _ _ _ _ i 8 (.inr (by decide))).trans rd,
    fun i f w away rd => (unchanged h dir handle head_ i f (.inl (by simpa using away))).trans rd⟩

theorem discover_patch {m n : Memory} {xs ys tail : List Cell} (out : Partners.Found m n xs ys tail) :
    Patch m.heap n.heap (xs.map Cell.addr) :=
  ⟨fun i f _ sm rd => (out.field i f (.inr (by rcases sm with rfl|rfl <;> decide))).trans rd,
    fun i _ rd => (out.field i 8 (.inr (by decide))).trans rd,fun i f _ away rd => (out.field i f (.inl away)).trans rd⟩

theorem inputs {b m : Memory} {I dir l r A B es} (state : Ready b I dir l r A B es)
    (d : Bool) (ex : Extends b.heap m.heap) :
    let ys := cells (!d) A B
    let other := headers l r (!d)
    FingerTree.Code.read m.heap dir (side (!d))=some (.ptr other) ∧
    FingerTree.Code.read m.heap other 1=some (head ys) ∧ Chain m.heap 1 ys ∧ Increasing ys := by
  let ys := cells (!d) A B
  let other := headers l r (!d)
  have thr : Thread b.heap other ys := by cases d <;> first | exact state.roots.leftSource | exact state.roots.rightSource
  have equ : nextAt (ys.map Cell.addr) .nil=head ys := by cases ys <;> rfl
  refine ⟨Extends.read ex (state.directory.header _),Extends.read ex (equ ▸ thr.forward.1),ex.chain thr.cells,?_⟩
  have ordered := (BaseChain.of_canonical (state.legal.side_canonical (!d))).increasing
  rw [←state.side_points (!d)] at ordered
  exact (List.pairwise_map (f:=Cell.point) (R:=fun a b : Point => a.1<b.1)).mp ordered

theorem dir_apart {b : Memory} {I dir l r A B es} (state : Ready b I dir l r A B es)
    (d : Bool) (xs : List Cell) (isNew : ∀ a∈xs.map Cell.addr, a∉b.heap.keys) :
    dir∉xs.map Cell.addr ∧ dir∉touched (oldAt I es (cells (!d) A B)) xs := by
  obtain ⟨_,lk,_⟩ := fetch state.roots.leftHeader
  have away : dir∉xs.map Cell.addr := fun h => isNew _ h (Finmap.mem_of_lookup_eq_some lk)
  refine ⟨away,fun h => ?_⟩
  obtain ⟨q,hq,inc⟩ := List.mem_flatMap.mp h
  have no : dir≠q.addr := fun e => away (e ▸ List.mem_map_of_mem (f:=Cell.addr) hq)
  cases hit : oldAt I es (cells (!d) A B) q with
  | none => simp [writes,hit,no] at inc
  | some z =>
    obtain ⟨_,e,he,eq,_⟩ := state.opposite_location hit
    have noZ : dir≠z.handle := fun h => (state.privateHeaders e he).2.2 (eq.trans h.symm)
    simp [writes,hit,no,noZ] at inc

end DCH.Merger.Physical.SharedHandle.Discovery
