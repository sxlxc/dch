module
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.PayloadCells
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.SlabFootprint
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackChain
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate MergerBands SymbolicCreate
open TieBookWrapper (Heap)
open scoped Classical

private def restrict (h : Heap) (xs : Finset ℕ) : Heap :=
  Finmap.keysLookupEquiv.symm
    ⟨⟨h.keys ∩ xs,fun i => if i ∈ xs then h.lookup i else none⟩,fun i => by
      by_cases m : i ∈ xs <;> simp [m,Finmap.lookup_isSome,Finmap.mem_keys]⟩

private theorem restrict_lookup (h : Heap) (xs : Finset ℕ) (i : ℕ) :
    (restrict h xs).lookup i = if i ∈ xs then h.lookup i else none := by simp [restrict]

private theorem restrict_keep (h : Heap) (xs : Finset ℕ) : Agrees h (restrict h xs) xs :=
  fun i m => by rw [restrict_lookup,ite_eq_left m]

private theorem restrict_sub (h : Heap) (xs : Finset ℕ) : HeapSub (restrict h xs) h := by
  intro i r e
  by_cases m : i ∈ xs
  · simpa [restrict_lookup,m] using e
  · simp [restrict_lookup,m] at e


/-- Choose only the persistent rows read by the slab. In particular, unrelated
payload rows may change while the slab is waiting for the bridge stage. -/
theorem slabFootprint_local {p : Slab.Plan} {h f : Heap} (ready : Slab.Ready p h f) :
    ∃ b a payload, Slab.Footprint p h b a payload ∧ payload.keys ⊆ f.keys := by
  obtain ⟨b,a,foot⟩ := ready.footprint
  obtain ⟨⟨scratch,hp,sep,len,blocks⟩,⟨gs,gr,gp⟩,⟨ms,mr,mp⟩,⟨vs,vr,vp⟩,⟨ds,dr,dp⟩⟩ := foot.renew
  change a ∪ f = scratch ∪ f at hp
  have apart : a.Disjoint f := foot.scratchSep
  have eqScratch : a = scratch := by
    have same := congrArg (fun g => Arena.clearedRows g f.keys.toList) hp
    apply Finmap.ext_lookup
    intro i
    have eq := congrArg (Finmap.lookup i) same
    by_cases m : i ∈ f
    · exact (Finmap.lookup_eq_none.mpr (fun n => apart _ n m)).trans
        (Finmap.lookup_eq_none.mpr (fun n => sep _ n m)).symm
    · simp only [Arena.clearedRows_lookup,Finset.mem_toList,Finmap.mem_keys,m,ite_false] at eq
      rw [rows_union_comm apart,rows_union_comm sep,Finmap.lookup_union_right m,Finmap.lookup_union_right m] at eq
      exact eq
  subst scratch
  obtain ⟨G,gKeep⟩ := guards_footprint gp
  obtain ⟨M,mKeep⟩ := points_footprint mp
  obtain ⟨V,vKeep⟩ := points_footprint vp
  obtain ⟨D,dKeep⟩ := gaps_footprint dp
  let Z := (p.hook.root :: (p.hook.pre.toList ++ p.hook.post.toList ++ p.stop.toList ++
    p.vs.flatMap (fun v => [v.addr,v.cache]))).toFinset
  let targets := f.keys.filter fun i => i ∉ p.old ∧
    ∃ v ∈ p.vs, ∃ row, f.lookup v.addr = some row ∧ row 7 = .ptr i
  let X := G ∪ M ∪ V ∪ D ∪ targets ∪ Z
  let payload := restrict f X
  have sub := restrict_sub f X
  have keep : Agrees f payload X := restrict_keep f X
  have zKeep : Agrees f payload Z := keep.mono Finset.subset_union_right
  refine ⟨b,a,payload,⟨foot.partition,fun i r lk => foot.payloadSub i r (sub i r lk),?_,foot.cuts,
    ⟨⟨a,rfl,?_,len,blocks⟩,
      ⟨gs,gr,gKeep _ (keep.mono (by intro i m; simp [X,m]))⟩,
      ⟨ms,mr,mKeep _ (keep.mono (by intro i m; simp [X,m]))⟩,
      ⟨vs,vr,vKeep _ (keep.mono (by intro i m; simp [X,m]))⟩,
      ⟨ds,dr,dKeep _ (keep.mono (by intro i m; simp [X,m]))⟩⟩,
    ⟨?_,foot.source.simple,foot.source.caches,foot.source.order⟩,
    Finmap.mem_keys.mpr (zKeep.mem (by simp [Z]) (Finmap.mem_keys.mp foot.root)),
    zKeep.live (by intro i m; simp_all [Z]) foot.pre,
    zKeep.live (by intro i m; simp_all [Z]) foot.post,
    zKeep.live (by intro i m; simp_all [Z]) foot.last,foot.pool,?_⟩,?_⟩
  · exact fun i ma mf => apart i ma (by
      obtain ⟨row,lk⟩ := Finmap.mem_iff.mp mf
      exact Finmap.mem_of_lookup_eq_some (sub _ _ lk))
  · exact fun i ma mf => apart i ma (by
      obtain ⟨row,lk⟩ := Finmap.mem_iff.mp mf
      exact Finmap.mem_of_lookup_eq_some (sub _ _ lk))
  · have move {ls : List Loc} (path : Cuts.path f ls) (locs : ∀ v ∈ ls, v.addr ∈ Z ∧ v.cache ∈ Z) :
        Cuts.path payload ls := by
      induction ls with
      | nil => trivial
      | cons v ls ih =>
        obtain ⟨⟨row,lk,next,ptr⟩,pt,tail⟩ := path
        have vMem := locs v List.mem_cons_self
        exact ⟨⟨row,(zKeep _ vMem.1).trans lk,next,ptr⟩,point_frame pt (zKeep _ vMem.2),
          ih tail (fun q m => locs q (.tail _ m))⟩
    exact move foot.source.lane (fun v m => by
      have at_ (i : ℕ) (hi : i ∈ [v.addr,v.cache]) : i ∈ Z := by
        simp only [Z,List.mem_toFinset,List.mem_cons]
        exact Or.inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,m,hi⟩))
      exact ⟨at_ _ (by simp),at_ _ (by simp)⟩)
  · intro v mv r rd
    have lk := sub _ _ rd
    rcases foot.marks v mv r lk with nil | ⟨i,ptr,old | ⟨⟨q,hit,tag⟩,away⟩⟩
    · exact .inl nil
    · exact .inr ⟨i,ptr,.inl old⟩
    by_cases old : i ∈ p.old
    · exact .inr ⟨i,ptr,.inl old⟩
    have mem : i ∈ targets := Finset.mem_filter.mpr
      ⟨Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hit),old,v,mv,r,lk,ptr⟩
    exact .inr ⟨i,ptr,.inr ⟨⟨q,(keep i (by simp [X,mem])).trans hit,tag⟩,away⟩⟩
  · intro i m
    obtain ⟨row,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
    exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (sub _ _ lk))

#print axioms slabFootprint_local

end DCH.Unified.Merger.PhysMergerFinal.BackChain
