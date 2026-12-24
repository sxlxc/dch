module

public import DCH.Merger.MarkerScan
import Mathlib.Tactic

/-! # Preserving a maximal selected family when creating shortcuts

A cut confined strictly to a marker gap leaves the two selected ray exits
in place. The old shadow tests then prove maximality among all candidates
on the newly clipped hull, including candidates whose own exits moved.
-/

@[expose] public section
noncomputable section
namespace DCH
open Set
open scoped Classical

namespace PointCertificate
variable {S T : Finset Point} {H K : Finset Shortcut}

def withExits (c : PointCertificate S T H)
    (inside : c.origin ∈ interior (clippedRegion (upperClosure T) K))
    (l : c.left ∈ frontier (clippedRegion (upperClosure T) K))
    (r : c.right ∈ frontier (clippedRegion (upperClosure T) K)) : PointCertificate S T K :=
  ⟨c.origin,c.rays,inside,c.leftTime,c.rightTime,c.leftPos,c.rightPos,l,r⟩

/-- Retaining all selected origins and exits preserves maximality when
each newly eligible inner origin was eligible before the change. -/
theorem maximal_of_retained {Q : Finset (PointCertificate S T H)} (old : Maximal Q)
    (eligible : ∀ c : PointCertificate S T K, c.origin ∈ interior (clippedRegion (upperClosure T) H))
    (keep : {c // c ∈ Q} → PointCertificate S T K)
    (leftEq : ∀ c, (keep c).left = c.val.left)
    (rightEq : ∀ c, (keep c).right = c.val.right) :
    Maximal (Q.attach.image keep) := by
  have range (x : {c // c ∈ Q}) : (keep x).interval = x.val.interval := by
    unfold interval
    rw [leftEq,rightEq]
  constructor
  · intro a ha b hb ne
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
    change Disjoint (keep x).interval (keep y).interval
    rw [range,range]
    exact old.1 x.property y.property (fun eq => ne (congrArg keep (Subtype.ext eq)))
  · intro c
    have prev := eligible c
    obtain ⟨a,ha,b,hb,_,la,_,rb⟩ := c.rays.exits prev
    let v : PointCertificate S T H := ⟨c.origin,c.rays,prev,a,b,ha,hb,(la a ha.le).mpr rfl,(rb b hb.le).mpr rfl⟩
    obtain ⟨d,hd,x,hx,hx'⟩ := old.2 v
    let j : {c // c ∈ Q} := ⟨d,hd⟩
    let z := keep j
    have rl : z.right = d.right := rightEq j
    have ll : z.left = d.left := leftEq j
    have testR := (rightTest_iff d v).mpr (hx.1.trans hx'.2)
    have testL := (leftTest_iff v d).mpr (hx'.1.trans hx.2)
    have newR : c.left.1 ≤ z.right.1 := (rightTest_iff z c).mp (rl ▸ testR)
    have newL : z.left.1 ≤ c.right.1 := (leftTest_iff c z).mp (ll ▸ testL)
    have selfC := c.origin_mem.1.trans c.origin_mem.2
    have selfZ := z.origin_mem.1.trans z.origin_mem.2
    exact ⟨z,Finset.mem_image_of_mem keep (Finset.mem_attach _ _),max c.left.1 z.left.1,
      ⟨le_max_left ..,max_le selfC newL⟩,⟨le_max_right ..,max_le newR selfZ⟩⟩

end PointCertificate

namespace MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {M : Finset (MarkerGap S T H)}

private theorem clip_sub : clippedRegion (upperClosure T) (H ∪ family M) ⊆ clippedRegion (upperClosure T) H := by
  intro p hp
  obtain ⟨h,hc⟩ := mem_clippedRegion.mp hp
  exact mem_clippedRegion.mpr ⟨h,fun k hk => hc k (Finset.mem_union_left _ hk)⟩

theorem frontier_at_marker {p : Point} (front : p ∈ frontier (clippedRegion (upperClosure T) H))
    (marker : ∀ m ∈ M, p.1 ∉ m.slab) :
    p ∈ frontier (clippedRegion (upperClosure T) (H ∪ family M)) := by
  have closed : IsClosed (clippedRegion (upperClosure T) H) := (isClosed_upperClosure T).inter
    (isClosed_iInter fun k => isClosed_iInter fun _ => k.halfplane_closed)
  have orig := mem_clippedRegion.mp (closed.closure_eq ▸ front.1)
  refine ⟨subset_closure (mem_clippedRegion.mpr ⟨orig.1,?_⟩),fun i => front.2 (interior_mono clip_sub i)⟩
  intro s hs
  rcases Finset.mem_union.mp hs with old | new
  · exact orig.2 s old
  · obtain ⟨m,hm,g,gl,gr,rfl⟩ := family_certified new
    by_contra! above
    have act : p.1 ∈ g.cut.extent (upperClosure T) := by
      obtain ⟨y,hy,yin⟩ := orig.1
      exact ⟨y,above.le.trans hy,yin⟩
    exact marker m hm (by simpa [slab,GapCut.slab,gl,gr] using g.cut_inside act)

/-- Conservative preexisting cuts and the newly scanned cuts yield the
same inside classification of the inner origins, and every selected exit
lying outside the open marker gaps stays on the frontier. -/
theorem preserve_selected {Q : Finset (PointCertificate S T H)} (maximal : PointCertificate.Maximal Q)
    (prev : ∀ s ∈ H, s.Local (upperClosure S) (upperClosure T))
    (markers : ∀ c ∈ Q, ∀ m ∈ M, c.left.1 ∉ m.slab ∧ c.right.1 ∉ m.slab) :
    ∃ keep : {c // c ∈ Q} → PointCertificate S T (H ∪ family M),
      (∀ c, (keep c).origin = c.val.origin ∧ (keep c).left = c.val.left ∧ (keep c).right = c.val.right) ∧
      PointCertificate.Maximal (Q.attach.image keep) := by
  have localCuts (k : Shortcut) (hk : k ∈ H ∪ family M) : k.Local (upperClosure S) (upperClosure T) := by
    rcases Finset.mem_union.mp hk with old | new
    · exact prev k old
    · exact (family_local new).2
  let keep (j : {c // c ∈ Q}) : PointCertificate S T (H ∪ family M) :=
    j.val.withExits ((clipped_classification localCuts j.val.rays.vertex.1).2.mpr
      ((clipped_classification prev j.val.rays.vertex.1).2.mp j.val.inside))
      (frontier_at_marker j.val.leftExit (fun m hm => (markers _ j.property m hm).1))
      (frontier_at_marker j.val.rightExit (fun m hm => (markers _ j.property m hm).2))
  exact ⟨keep,fun _ => ⟨rfl,rfl,rfl⟩,PointCertificate.maximal_of_retained maximal (fun c => interior_mono clip_sub c.inside) keep
    (fun _ => rfl) (fun _ => rfl)⟩

end MarkerGap
end DCH
