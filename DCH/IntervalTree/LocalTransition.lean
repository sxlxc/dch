module

public import DCH.IntervalTree.Stage
public import DCH.Parametric.ExteriorPayloads
import Mathlib.Tactic

/-! Apply an actual local deletion patch to the dynamic interval tree.
The unchanged report frame includes all other blocks and both exterior
runs of named chunks. The externally deleted ticket is unlinked even
when its old secondary retained it after it became hidden. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open Parametric Outer.Catalog Cslib.Algorithms.Lean Kinetic ChainTree Set
open scoped Classical
variable {H : Type} {D : ℕ→ℕ}

def patchOld (pat : Outer.Catalog.Patch) := reports pat.left pat.right pat.retired
def patchNew (pat : Outer.Catalog.Patch) := reports pat.left pat.right pat.born

def applyPatch (g : ℕ) (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ)
    (s : Mutable H) (pat : Outer.Catalog.Patch) (i : ℕ) : TimeM ℕ (Mutable H) :=
  let retired := pat.retired.flatMap (fun c => c.points.map tag)
  let z := transact hp point tag g s retired (patchNew pat)
  let d := discard hp point z.ret i
  ⟨d.ret,z.time+d.time+(describe pat.left pat.right (pat.born.map Piece.points)).time+2*retired.length+3⟩

theorem handles_reports (tag : Point→ℕ) (left right : Option Point) (cs : List Piece) :
    reportHandles tag (reports left right cs)=cs.flatMap (fun c => c.points.map tag) := by
  induction cs generalizing left with
  | nil => rfl
  | cons c cs ih =>
    rw [reports_cons,List.flatMap_cons]
    change _++reportHandles tag (reports (some c.last) right cs)=_
    rw [ih]
    apply congrArg (·++_)
    have eq := (arcStream_size left ((cs.head?.map Piece.first).or right) c.points).1
    exact (List.map_map ..).symm.trans (congrArg (List.map tag) eq)

theorem perm_handles {a b : List Payload} (tag : Point→ℕ) (perm : a.Perm b) :
    (reportHandles tag a).Perm (reportHandles tag b) := perm.flatMap_right _

theorem Stage.patch {g hp point tag s pool} (hg : 2≤g) (frame : List Payload)
    (tree : Outer.Catalog.Tree) (S : Finset Point) (h base : ℕ) (pos : 0<h) (geo : Represents tree S h)
    (p : Point) (seen : p ∈ UpperChain S) (fresh : List Point) (exposed : fresh=JoinDelete.newlyVisible S (S.erase p))
    (w : Stage (H:=H) (D:=D) g hp point tag s pool (frame++reports none none (sequence tree)))
    (inj : Set.InjOn point pool) (tickets : ∀ a ∈ S, point (tag a)=a ∧ tag a ∈ pool)
    (frameUnique : (reportHandles tag frame).Nodup) (other : ∀ i ∈ reportHandles tag frame, i ∉ S.image tag) :
    let pat := (update tree base h p fresh).ret
    Stage g hp point tag (applyPatch g hp point tag s pat (tag p)).ret (pool.erase (tag p))
      (frame++reports none none (sequence pat.tree)) := by
  let pat := (update tree base h p fresh).ret
  let old := patchOld pat
  let born := patchNew pat
  let T := S.erase p
  let before := reports none none (sequence tree)
  let after_ := reports none none (sequence pat.tree)
  obtain ⟨L,R,F,G,_,_,pre,post,_,_⟩ := exterior_reports tree S h base pos geo p seen fresh exposed
  change before=F++old++G at pre
  change after_=F++born++G at post
  have freshRep := (update_ok tree S h base pos geo p seen fresh exposed).1
  let oldPart : Maintained.Partition S h := ⟨_,geo.1,geo.2⟩
  let newPart : Maintained.Partition T h := ⟨_,freshRep.1,freshRep.2⟩
  have oldIDs : reportHandles tag before=(UpperChain S).map tag := block_handles oldPart tag
  have newIDs : reportHandles tag after_=(UpperChain T).map tag := block_handles newPart tag
  have simple (B : Finset Point) (sub : B⊆S) : ((UpperChain B).map tag).Nodup := by
    apply List.Nodup.map_on
    · intro a ha b hb eq
      exact (tickets _ (sub (upperVertices_subset _ (mem_upperChain.mp ha)))).1.symm.trans ((congrArg point eq).trans (tickets _ (sub (upperVertices_subset _ (mem_upperChain.mp hb)))).1)
    · exact (upperChain_increasing B).imp (fun lt e => lt.ne (congrArg Prod.fst e))
  have ids (B : Finset Point) (sub : B⊆S) (z) (truth : reportHandles tag z=(UpperChain B).map tag) :
      (reportHandles tag (frame++z)).Nodup := by
    rw [handles_append,truth]
    refine List.nodup_append'.mpr ⟨frameUnique,simple B sub,?_⟩
    intro i mem hit; obtain ⟨a,ha,eq⟩ := List.mem_map.mp hit
    exact other i mem (eq ▸ Finset.mem_image_of_mem _ (sub (upperVertices_subset _ (mem_upperChain.mp ha))))
  let fixed := frame++F++G
  have rearrange (changed : List Payload) : (frame++(F++changed++G)).Perm (fixed++changed) := by
    simpa only [fixed,List.append_assoc] using (List.perm_append_comm (l₁:=changed) (l₂:=G)).append_left (frame++F)
  have perm₁ : (frame++before).Perm (fixed++old) := pre ▸ rearrange old
  have perm₂ : (frame++after_).Perm (fixed++born) := post ▸ rearrange born
  have preUnique := (perm_handles tag perm₁).nodup_iff.mp (ids S (by rfl) before oldIDs)
  have postUnique := (perm_handles tag perm₂).nodup_iff.mp (ids T (Finset.erase_subset ..) after_ newIDs)
  have inOld (i) (hi : i ∈ reportHandles tag old) : i ∈ pool := by
    have big : i ∈ reportHandles tag before := by rw [pre,handles_append,handles_append]; exact List.mem_append_left _ (List.mem_append_right _ hi)
    rw [oldIDs] at big; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp big; exact (tickets _ (upperVertices_subset _ (mem_upperChain.mp ha))).2
  have bornSub {r} (hr : r ∈ born) : r ∈ after_ := post ▸ List.mem_append_left _ (List.mem_append_right _ hr)
  have newProps := describe_ok [] [] newPart.chunks T (by simpa using newPart.sequence.symm) (fun c hc => List.ne_nil_of_length_pos (newPart.packed c hc).1)
  have allow (r) (hr : r ∈ born) (a : Arc) (ha : a ∈ r.arcs) : tag a.point ∈ pool := by
    have m : tag a.point ∈ reportHandles tag after_ := mem_reportHandles.mpr ⟨_,r,bornSub hr,a,ha,rfl,rfl⟩
    rw [newIDs] at m; obtain ⟨b,hb,eq⟩ := List.mem_map.mp m
    exact eq ▸ (tickets _ (Finset.mem_of_mem_erase (upperVertices_subset _ (mem_upperChain.mp hb)))).2
  have changed := Stage.replace hg fixed old born (w.congr (fun _ => perm₁.mem_iff)) inj preUnique postUnique inOld allow
    (fun r hr => ⟨T,newProps.2.1 r (bornSub hr)⟩)
  have staged := changed.congr (fun _ => perm₂.mem_iff.symm)
  have deleted : tag p ∉ reportHandles tag (frame++after_) := by
    rw [handles_append,newIDs]; intro hit; rcases List.mem_append.mp hit with ext|inner
    · exact other _ ext (Finset.mem_image_of_mem _ (upperVertices_subset _ (mem_upperChain.mp seen)))
    · obtain ⟨q,hq,eq⟩ := List.mem_map.mp inner
      have belongs := upperVertices_subset _ (mem_upperChain.mp hq)
      exact (Finset.mem_erase.mp belongs).1 ((tickets _ (Finset.mem_of_mem_erase belongs)).1.symm.trans ((congrArg point eq).trans (tickets _ (upperVertices_subset _ (mem_upperChain.mp seen))).1))
  have retired : reportHandles tag old=pat.retired.flatMap (fun c => c.points.map tag) := handles_reports ..
  change Stage g hp point tag (Maintenance.discard hp point (transact hp point tag g s (pat.retired.flatMap (fun c : Piece => c.points.map tag)) born).ret (tag p)).ret (pool.erase (tag p)) (frame++after_)
  rw [←retired]; exact staged.discard (tag p) deleted

end DCH.IntervalTree.Maintenance
