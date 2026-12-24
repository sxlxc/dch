module
public import DCH.Unified.Merger.DisjointCore.Archive
public import DCH.Merger.ShadowTest
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CorrespBridge
open DCH.Merger GuardIndex
open scoped Classical

/-- An origin determines its rays and their first exits for a fixed clipped region. -/
theorem certificate_origin_injective {S T : Finset Point} {H : Finset Shortcut} :
    Function.Injective (PointCertificate.origin (S:=S) (T:=T) (H:=H)) := by
  rintro ⟨p,r,hr,a,b,ha,hb,la,lb⟩ ⟨q,s,hs,c,d,hc,hd,lc,ld⟩ eq
  change p = q at eq
  subst q
  obtain ⟨rr,ll⟩ := r.directions_unique s
  have rays : r = s := by cases r; cases s; simp_all
  subst s
  obtain ⟨l,_,u,_,_,left,_,right⟩ := r.exits hr
  have ea := (left a ha.le).mp la
  have ec := (left c hc.le).mp lc
  have eb := (right b hb.le).mp lb
  have ed := (right d hd.le).mp ld
  subst a
  subst b
  subst c
  subst d
  rfl

theorem fields_eq_of_origins {S T : Finset Point} {H : Finset Shortcut}
    {P Q : Finset (PointCertificate S T H)} {Y X : Finset (EdgeEquality S T H)}
    (origin : P.image PointCertificate.origin = Q.image PointCertificate.origin)
    (oldCross : ∀ e : EdgeEquality S T H, e.point ∈ Y.image EdgeEquality.point)
    (newCross : ∀ e : EdgeEquality S T H, e.point ∈ X.image EdgeEquality.point) :
    fields P Y = fields Q X := by
  have selected := (Finset.image_injective certificate_origin_injective) origin
  have cross : Y.image EdgeEquality.point = X.image EdgeEquality.point := by
    ext p
    exact ⟨fun m => by obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp m; exact newCross e,
      fun m => by obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp m; exact oldCross e⟩
  rw [fields,fields,selected,cross]

end DCH.Unified.Merger.PhysMergerFinal.CorrespBridge
