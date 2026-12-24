module

public import DCH.Parametric.StageLayout

/-! Apply a public addressed primary deletion to the secondary index.
The slot membership and all disjoint-frame hypotheses are derived from
the live allocator and the post-update projection. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical

def applyRemoved {σ rep V E dep} (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (g : ℕ)
    (s : Mutable V) (z : Removed (σ := σ) rep dep) : TimeM ℕ (Mutable V) :=
  match z.patch with
  | none => Maintenance.discard hp point s (tag z.primary.point)
  | some pat => applyPatch g hp point tag s pat (tag z.primary.point)

theorem stage_erase {σ ops rep φ C H D j V E} {hs : Merger.Spec (σ := σ) ops rep φ C} {A : Instance H D}
    (f : Frame hs A j) (i : Address) (c : Cell (epochHeight j)) (lookup : f.epoch.head.directory.cells i=some c)
    (alive : c.live=true) (big : 256≤j) (mon : Monotone D)
    (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (s : Mutable V)
    (pool : Finset ℕ) (inj : Set.InjOn point pool) (tickets : ∀ z ∈ f.epoch.lines,point (tag z)=z ∧ tag z ∈ pool)
    (stage : Stage (degree j) hp point tag s pool (payloads (f.store.views f.valid))) :
    let result := f.erase i c lookup alive big mon
    Stage (degree j) hp point tag (applyRemoved hp point tag (degree j) s result.data).ret (pool.erase (tag c.line))
      (payloads (result.after.store.views result.after.valid)) := by
  let g := degree j
  let h := rankBudget j
  let z := f.erase i c lookup alive big mon
  let out := z.data
  let slots := f.epoch.head.ranks.flatten
  let rest := slots.erase c.slot
  let view := f.store.view f.valid
  let frame := rest.map view
  let cur := view c.slot
  let S := cur.lines
  have belongs : c.line ∈ S := (f.epoch.valid.2.2.points _ _).2 ⟨i,c,lookup,rfl,alive,rfl⟩
  have active : c.slot ∈ slots := by
    by_contra absent
    have vacant := f.epoch.valid.1.unused _ absent
    have e : S=∅ := by change (BlockState.primary hs).lines (f.epoch.shadow.layer.blocks.get c.slot)=∅; rw [vacant,(BlockState.primary hs).empty_set]
    exact Finset.notMem_empty _ (e ▸ belongs)
  have perm : slots.Perm (c.slot::rest) := List.perm_cons_erase active
  have both : (f.store.views f.valid).Perm (cur::frame) := perm.map view
  have sep : separate (cur::frame) := (List.Perm.pairwise_iff (fun {a b : View h} (h : Disjoint a.lines b.lines) => h.symm) both).mp (frame_separate f)
  obtain ⟨outside,others⟩ := List.pairwise_cons.mp sep
  have all (v) (hv : v ∈ cur::frame) (p) (mem : p ∈ v.lines) : point (tag p)=p ∧ tag p ∈ pool :=
    tickets _ ((frame_covered f) ▸ mem_covered.mpr ⟨v,both.mem_iff.mpr hv,mem⟩)
  have decode (p) (mem : p ∈ covered frame) : point (tag p)=p := by
    obtain ⟨v,m,pv⟩ := mem_covered.mp mem; exact (all _ (List.mem_cons_of_mem _ m) _ pv).1
  have discharge (i) (m : i ∈ reportHandles tag (payloads frame)) (bad : i ∈ S.image tag) : False := by
    obtain ⟨a,ma,idx⟩ := frame_member m
    obtain ⟨b,mb,idx'⟩ := Finset.mem_image.mp bad
    have same : a=b := (decode a ma).symm.trans ((congrArg point (idx.trans idx'.symm)).trans (all cur List.mem_cons_self b mb).1)
    obtain ⟨v,mv,av⟩ := mem_covered.mp ma
    exact Finset.disjoint_left.mp (outside v mv) mb (same ▸ av)
  have before : Stage g hp point tag s pool (payloads frame++cur.payloads) :=
    stage.congr (fun t => ((both.flatMap_right View.payloads).trans List.perm_append_comm).mem_iff)
  let remaining (t : Tree) := payloads frame++reports none none (sequence t)
  have projection := erase_layout hs f.store h f.epoch.valid.2.2 i out z.returned
  have same (r) (hr : r ∈ rest) : z.after.chunks.get r=f.chunks.get r := by
    have other : r≠c.slot := fun e => (List.nodup_append.mp f.epoch.valid.1.distinct).1.not_mem_erase (e ▸ hr)
    change z.after.store.chunks.get r=_; rw [←z.updated,projection,z.slot,ite_eq_right other]; rfl
  have perms : (payloads (z.after.store.views z.after.valid)).Perm (remaining (z.after.chunks.get c.slot)) := by
    rw [store_payloads z.after.store z.after.valid]
    change (treeReports (z.after.epoch.head.ranks.flatten.map z.after.chunks.get)).Perm _
    rw [z.ranks]
    let lists := (perm.map z.after.chunks.get).flatMap_right (fun t => reports none none (sequence t))
    have mapped : rest.map z.after.chunks.get=rest.map f.chunks.get := List.map_congr_left same
    change (treeReports (slots.map z.after.chunks.get)).Perm
      (reports none none (sequence (z.after.chunks.get c.slot))++treeReports (rest.map z.after.chunks.get)) at lists
    rw [mapped] at lists
    have clean : payloads frame=treeReports (rest.map f.chunks.get) := by rw [payload_trees]; simp only [frame,List.map_map]; rfl
    unfold remaining; rw [clean]; exact lists.trans List.perm_append_comm
  obtain ⟨_,_,patch,_⟩ := remove_origin hs f.store h f.epoch.valid.2.2 i out z.returned
  have postCur : z.after.chunks.get c.slot=(out.patch.map Patch.tree).getD cur.tree := by
    change z.after.store.chunks.get c.slot=_; rw [←z.updated,projection,z.slot,ite_eq_left rfl]; rfl
  have pos : 0<h := Nat.add_pos_left (by decide) _
  have arity : 2≤g := Nat.pow_le_pow_right (by decide : 0<2) (epoch_scales big).1
  cases hit : out.primary.hit with
  | false =>
    have no : out.patch=none := by simpa only [hit,Bool.false_eq_true,ite_false] using patch
    have off : tag c.line ∉ reportHandles tag (payloads frame++cur.payloads) := by
      rw [handles_append,show reportHandles tag cur.payloads=(UpperChain S).map tag from block_handles cur.part tag]
      intro m
      rcases List.mem_append.mp m with left|right
      · exact discharge _ left (Finset.mem_image_of_mem _ belongs)
      · obtain ⟨b,mb,e⟩ := List.mem_map.mp right
        have eq := (all cur List.mem_cons_self b (upperVertices_subset _ (mem_upperChain.mp mb))).1.symm.trans
          ((congrArg point e).trans (all cur List.mem_cons_self _ belongs).1)
        exact Bool.noConfusion (hit.symm.trans (z.hit.mpr (eq ▸ mb)))
    have after_ := before.discard (tag c.line) off
    have sameTree : z.after.chunks.get c.slot=cur.tree := by simpa [no] using postCur
    change Stage g hp point tag (applyRemoved hp point tag g s out).ret _ _
    rw [applyRemoved,no,z.line]; apply after_.congr
    intro r; rw [perms.mem_iff,sameTree]; try rfl
  | true =>
    let pat := (update cur.tree f.fresh h c.line out.primary.exposed).ret
    have yes : out.patch=some pat := by
      have loc : out.primary.slot=c.slot := z.slot
      have line : out.primary.point=c.line := z.line
      change out.patch=some (update (f.store.chunks.get c.slot) f.store.fresh h c.line out.primary.exposed).ret
      simpa only [hit,ite_true,loc,line] using patch
    have after_ := Stage.patch arity (payloads frame) cur.tree S h f.fresh pos cur.valid c.line (z.hit.mp hit)
      out.primary.exposed z.exposed before inj (all cur List.mem_cons_self) (frame_nodup others tag point decode) discharge
    have sameTree : z.after.chunks.get c.slot=pat.tree := by simpa [yes] using postCur
    change Stage g hp point tag (applyRemoved hp point tag g s out).ret _ _
    rw [applyRemoved,yes,z.line]; apply after_.congr
    intro r; rw [perms.mem_iff,sameTree]

end DCH.Parametric.Outer.Catalog
