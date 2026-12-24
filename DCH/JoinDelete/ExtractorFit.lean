module

public import DCH.JoinDelete.ExtractorPairing
import Mathlib.Tactic

/-! The transferred merger output becomes a persistent, doubly threaded
extractor leaf. Its original bases and forward chain survive the retirement
of previous leaf occurrences. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorInstall
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Mem Code)
open scoped Classical

private theorem old_subset {xs : List Binding} {i : ℕ} (key : i∈retired xs) : i∈xs.flatMap Binding.rows := by
  obtain ⟨e,he,old⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp key)
  exact List.mem_flatMap.mpr ⟨e,he,List.mem_append_right _ old⟩

private theorem retained_index (f : Binding→ℕ) (inside : ∀ e,f e∈[e.parent,e.leaf,e.base])
    {xs : List Binding} (sep : (xs.flatMap Binding.rows).Nodup) {i : ℕ} (hit : i∈xs.map f) : i∉retired xs := by
  induction xs with
  | nil => simp at hit
  | cons e xs ih =>
    obtain ⟨one,rest,apart⟩ := List.nodup_append.mp sep
    intro old
    change i∈(e.old.toList++xs.flatMap (fun q => q.old.toList)).toFinset at old
    rcases List.mem_cons.mp hit with same|later
    · subst i
      have left := inside e
      rcases List.mem_append.mp (List.mem_toFinset.mp old) with here|elsewhere
      · exact (List.nodup_append.mp one).2.2 _ left _ here rfl
      · exact apart _ (List.mem_append_left _ left) _ (old_subset (List.mem_toFinset.mpr elsewhere)) rfl
    · rcases List.mem_append.mp (List.mem_toFinset.mp old) with here|elsewhere
      · obtain ⟨q,hq,id⟩ := List.mem_map.mp later
        exact apart _ (List.mem_append_right _ here) _ (List.mem_flatMap.mpr ⟨q,hq,List.mem_append_left _ (inside q)⟩) id.symm
      · exact ih rest later (List.mem_toFinset.mpr elsewhere)

private theorem reversed {h owner prev xs} (post : AfterList h owner prev xs) :
    Links h 8 (xs.map Binding.leaf).reverse prev := by
  induction xs generalizing prev with
  | nil => trivial
  | cons e xs ih =>
    rw [List.map_cons,List.reverse_cons,links_append]
    exact ⟨ih post.2,post.1.previous,trivial⟩

private theorem last_rev (xs : List Binding) (prev : Word) : last prev xs=nextAt (xs.map Binding.leaf).reverse prev := by
  induction xs generalizing prev with
  | nil => rfl
  | cons e xs ih =>
    rw [List.map_cons,List.reverse_cons,nextAt_append]
    exact ih (.ptr e.leaf)

private theorem head_map {xs : List Binding} {ys : List Cell} {f : Binding→ℕ}
    (eq : xs.map f=ys.map Cell.addr) : headOf f xs=head ys := by
  change ptr (xs.head?.map f)=_
  rw [←List.head?_map,eq,List.head?_map];cases ys <;> rfl

private theorem payload_copy {h k : Storage} {q : Cell} (ok : HasPayload h q)
    (shell : FingerTree.Code.read k q.addr 0=FingerTree.Code.read h q.addr 0)
    (base : ∀ f,f=0 ∨ f=1 → FingerTree.Code.read k q.base f=FingerTree.Code.read h q.base f) : HasPayload k q := by
  obtain ⟨r,lk,x,y⟩ := ok.2
  obtain ⟨w,lw,a⟩ := fetch ((base 0 (.inl rfl)).trans (show FingerTree.Code.read h q.base 0=some (.scalar q.point.1) by simp [FingerTree.Code.read,lk,x]))
  exact ⟨shell.trans ok.1,w,lw,a,by simpa [FingerTree.Code.read,lw,lk,y] using base 1 (.inr rfl)⟩

theorem Published.thread {h k : Storage} {owner root dir count es xs}
    (pub_ : Published k root owner dir count es) (start : Chain h 1 xs)
    (leaves : es.map Binding.leaf=xs.map Cell.addr) (bases : es.map Binding.base=xs.map Cell.base)
    (sep : (es.flatMap Binding.rows).Nodup) (roots : ∀ i∈es.flatMap Binding.rows,i≠root ∧ i≠owner)
    (coords : ∀ i f,f=0 ∨ f=1 → i≠root → i≠owner → i∉retired es →
      FingerTree.Code.read k i f=FingerTree.Code.read h i f) : Thread k owner xs := by
  have rows (f : Binding→ℕ) (inside : ∀ e,f e∈[e.parent,e.leaf,e.base]) (i) (hi : i∈es.map f) :
      i≠root ∧ i≠owner ∧ i∉retired es := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    have mem := roots _ (List.mem_flatMap.mpr ⟨e,he,List.mem_append_left _ (inside e)⟩)
    exact ⟨mem.1,mem.2,retained_index f inside sep hi⟩
  have leaf (i) (hi : i∈xs.map Cell.addr) := rows Binding.leaf (fun _ => by simp) i (leaves ▸ hi)
  have base (i) (hi : i∈xs.map Cell.base) := rows Binding.base (fun _ => by simp) i (bases ▸ hi)
  have same (q : Cell) (hq : q∈xs) : HasPayload k q := by
    have a := leaf q.addr (List.mem_map_of_mem hq)
    have b := base q.base (List.mem_map_of_mem hq)
    exact payload_copy (Chain.hasPayload start hq) (coords _ 0 (.inl rfl) a.1 a.2.1 a.2.2)
      (fun f hf => coords _ f hf b.1 b.2.1 b.2.2)
  have front := (chain_fields start).copy (k:=k) fun i hi =>
    coords _ 1 (.inr rfl) (leaf i hi).1 (leaf i hi).2.1 (leaf i hi).2.2
  have tail := pub_.final_
  rw [last_rev,leaves] at tail
  refine ⟨⟨?_,front⟩,⟨tail,leaves ▸ reversed pub_.occurrences⟩,
    List.nodup_cons.mpr ⟨fun bad => (leaf owner bad).2.1 rfl,start.nodup⟩,build_chain xs front same⟩
  have eq := head_map leaves
  have hd := pub_.first
  rw [eq] at hd
  cases xs <;> exact hd

/-- Perform the entire installation from geometric hulls and the actual
new merger handles. The parent and leaf node headers remain outside the
point slots and stable bases. -/
theorem from_hulls (m : Mem) {h d S outer out root owner dir} {count : ℕ} {pivot report loc}
    (keep : Extends h m.heap) (src : JoinVisibility.HullList d h S outer) (reply : JoinVisibility.HullList d m.heap S out)
    (low : Cell→Option ℕ) (lower : ∀ c∈outer,Lower h c (low c)) (fresh : ∀ c∈out,c.addr∉h.keys)
    (handles : LocatorPublication.Published m.heap loc out)
    (directory : ∀ c∈out,FingerTree.Code.read m.heap (loc c.point) 8=some (.ptr dir))
    (nonempty : outer≠[]) (parent : m.reg 15=head outer) (leaf : m.reg 0=head out) (own : m.reg 11=.ptr owner)
    (header : ∀ c∈outer,FingerTree.Code.read h c.addr 2=some (.ptr root))
    (count_ : FingerTree.Code.read h root 2=some (.scalar count)) (held : FingerTree.Code.read h root 6=some report)
    (saved : FingerTree.Code.read h root 7=some (.ptr pivot)) (existsOwner : owner∈h.keys) (ne : root≠owner)
    (apart : ∀ c∈outer,∀ i∈[c.addr,c.base]++(low c).toList,i≠root ∧ i≠owner) :
    ∃ n es,program.Runs m n (40*outer.length+31) m.size ∧ Published n.heap root owner dir count es ∧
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
        exact ⟨n,e::es,len ▸ run,posted,parents,leaves,bases,oldIds,thread,⟨thread.cells,reply.points,reply.handles⟩,
          packet,old,root_,keys,exact_,rootFields,parents ▸ parentFields,coords⟩

end DCH.JoinDelete.Physical.ExtractorInstall
