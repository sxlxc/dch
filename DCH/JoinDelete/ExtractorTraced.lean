module

public import DCH.JoinDelete.ExtractorFit
import Mathlib.Tactic

/-! Retain the binding between every installed slot and its input handle. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorInstall
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Mem Code)
open scoped Classical

theorem traced (m : Mem) {h d S outer out root owner dir} {count : ℕ} {pivot report loc}
    (keep : Extends h m.heap) (src : JoinVisibility.HullList d h S outer) (reply : JoinVisibility.HullList d m.heap S out)
    (low : Cell→Option ℕ) (lower : ∀ c∈outer,Lower h c (low c)) (fresh : ∀ c∈out,c.addr∉h.keys)
    (handles : LocatorPublication.Published m.heap loc out)
    (directory : ∀ c∈out,FingerTree.Code.read m.heap (loc c.point) 8=some (.ptr dir))
    (nonempty : outer≠[]) (parent : m.reg 15=head outer) (leaf : m.reg 0=head out) (own : m.reg 11=.ptr owner)
    (header : ∀ c∈outer,FingerTree.Code.read h c.addr 2=some (.ptr root))
    (count_ : FingerTree.Code.read h root 2=some (.scalar count)) (held : FingerTree.Code.read h root 6=some report)
    (saved : FingerTree.Code.read h root 7=some (.ptr pivot)) (existsOwner : owner∈h.keys) (ne : root≠owner)
    (apart : ∀ c∈outer,∀ i∈[c.addr,c.base]++(low c).toList,i≠root ∧ i≠owner) :
    ∃ n es,program.Runs m n (40*outer.length+31) m.size ∧ Published n.heap root owner dir count es ∧ BeforeList m.heap es ∧
      es.map Binding.parent=outer.map Cell.addr ∧ es.map Binding.leaf=out.map Cell.addr ∧
      es.map Binding.base=out.map Cell.base ∧ es.map Binding.old=outer.map low ∧
      Thread n.heap owner out ∧ JoinVisibility.HullList d n.heap S out ∧
      n.reg 0=report ∧ n.reg 2=.ptr pivot ∧ n.reg 12=.ptr root ∧ n.heap.keys=m.heap.keys\retired es ∧
      (∀ i∉root::owner::es.flatMap Binding.rows,n.heap.lookup i=m.heap.lookup i) ∧
      (∀ f,f≠0 → FingerTree.Code.read n.heap root f=FingerTree.Code.read m.heap root f) ∧
      (∀ i∈outer.map Cell.addr,∀ f,f≠3 → f≠5 → FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f) ∧
      ∀ i f,f=0 ∨ f=1 → i≠root → i≠owner → i∉retired es → FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f := by
  obtain ⟨es,parents,leaves,bases,oldIds,sep,ready,foot⟩ := prepare outer out low loc keep src reply lower fresh handles
  have len : es.length=outer.length := by simpa using congrArg List.length parents
  cases es with
  | nil => simp_all
  | cons e es =>
    cases outer with
    | nil => contradiction
    | cons c cs =>
      cases out with
      | nil => simp at leaves
      | cons q qs =>
        have par := (List.cons.inj parents).1
        have atLeaf := (List.cons.inj leaves).1
        have liveRoot := Finmap.mem_of_lookup_eq_some (fetch count_).choose_spec.1
        have outside (i) (hi : i∈(e::es).flatMap Binding.rows) : i≠root ∧ i≠owner := by
          rcases foot i hi with a|a|a|⟨cell,in_,address⟩
          · obtain ⟨cell,in_,rfl⟩ := List.mem_map.mp a
            exact apart _ in_ _ (by simp)
          · obtain ⟨cell,in_,rfl⟩ := List.mem_map.mp a
            exact ⟨fun eq => fresh cell in_ (eq ▸ liveRoot),fun eq => fresh cell in_ (eq ▸ existsOwner)⟩
          · obtain ⟨cell,in_,rfl⟩ := List.mem_map.mp a
            exact apart _ in_ _ (by simp)
          · exact apart _ in_ _ (by simp [address])
        have same : e.handle=loc q.point := by
          have obs := ready.1.locator
          rw [atLeaf] at obs
          exact Word.ptr.inj (Option.some.inj (obs.symm.trans (handles q List.mem_cons_self)))
        obtain ⟨row,lo⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp existsOwner))
        obtain ⟨n,run,posted,packet,old,root_,keys,exact_,rootFields,parentFields,coords⟩ := program_runs m e es root owner dir count pivot report ready sep
          (par ▸ parent) (atLeaf ▸ leaf) own (par ▸ SourceSplice.Extends.read keep (header c List.mem_cons_self))
          (same ▸ directory q List.mem_cons_self) (SourceSplice.Extends.read keep count_) (SourceSplice.Extends.read keep held)
          (SourceSplice.Extends.read keep saved) (Finmap.mem_of_lookup_eq_some (keep _ _ lo)) ne
          (fun hit => (outside _ hit).1 rfl) (fun hit => (outside _ hit).2 rfl)
        have thread := posted.thread reply.chain leaves bases sep outside coords
        exact ⟨n,e::es,len ▸ run,posted,ready,parents,leaves,bases,oldIds,thread,⟨thread.cells,reply.points,reply.handles⟩,
          packet,old,root_,keys,exact_,rootFields,parents ▸ parentFields,coords⟩

end DCH.JoinDelete.Physical.ExtractorInstall
