module
public import DCH.Unified.Merger.PhysMergerFinal.Retire.Remaining
public import DCH.Unified.Merger.PhysMergerFinal.Retire.Stationary
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Cost
import Mathlib.Tactic

/-! Both outcomes leave every other worklist payload and the surrounding frame in place.
Relinking the preceding header can change only its work pointer. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SplitterFast (fastSplitter)
open Launch (oldInner oldOuter edited family End Scanned)
open CutList
open CertRefine.Seed (Contains)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z y : SiteData}
  {back : Bool} {s v : State} {τ : Params} {i : Fin 24} {n k : ℕ}
  {pre post : List SiteData}


structure Preserved (h g : Heap) (rows : List SiteData) (z : SiteData) : Prop where
  outside : ∀ j ∉ rows.flatMap SiteData.ids, ∀ r, h.lookup j = some r → g.lookup j = some r
  content : ∀ y ∈ rows, y ≠ z → ∀ j ∈ contentKeys y, ∀ r, h.lookup j = some r → g.lookup j = some r
  header : ∀ y ∈ rows, y ≠ z → ∀ p q l r w, h.lookup y.addr = some (siteRow y p q l r w) →
    ∃ w', g.lookup y.addr = some (siteRow y p q l r w')

namespace Preserved
variable {g : Heap} {rows : List SiteData} {x : Data} {sd : Bool} {l r : Word}

private theorem other (mem : y ∈ pre ++ z::post) (ne : y ≠ z) : y ∈ pre ++ post := by
  simp only [List.mem_append,List.mem_cons,ne,false_or] at mem ⊢
  exact mem

theorem retired (out : Retire.Indexed s v pre z post)
    (nd : ((pre ++ z::post).flatMap SiteData.ids).Nodup) :
    Preserved s.heap v.heap (pre ++ z::post) z := by
  refine ⟨fun _ off _ rd => (out.outside off).trans rd,?_,?_⟩
  · intro y mem ne j hit _ rd
    exact (out.contents nd (other mem ne) _ hit).trans rd
  intro y mem ne p q l r w hd
  obtain ⟨g,del,link⟩ := out.effects
  exact link.header (y:=y) ((del.away y.addr (Retire.Indexed.apart nd (other mem ne)
    (by simp [SiteData.ids]))).trans hd)

theorem replaced (nd : ((pre ++ z::post).flatMap SiteData.ids).Nodup)
    (stable : ∀ j ∉ z.ids, ∀ r, h.lookup j = some r → g.lookup j = some r) :
    Preserved h g (pre ++ z::post) z := by
  refine ⟨fun j off => stable _ (fun hit => off (List.mem_flatMap.mpr ⟨z,by simp,hit⟩)),?_,?_⟩
  · intro y mem ne j hit
    exact stable _ (Retire.Indexed.apart nd (other mem ne)
      ((split_keys _).mem_iff.mpr (List.mem_append_right _ hit)))
  intro y mem ne p q l r w hd
  exact ⟨w,stable _ (Retire.Indexed.apart nd (other mem ne) (by simp [SiteData.ids])) _ hd⟩

theorem stationary (a : Preserved h g rows z) (mem : y ∈ rows) (ne : y ≠ z)
    (src : StampedPayload x sd h y l r) : StampedPayload x sd g y l r := by
  obtain ⟨p,q,w,hd,tree⟩ := src.header
  obtain ⟨w',read⟩ := a.header _ mem ne _ _ _ _ _ hd
  refine ⟨?_,⟨p,q,w',read,tree⟩,src.closed,src.flags,?_,src.plain,src.length,src.inner⟩
  · intro j row rd
    exact a.content _ mem ne _ (List.mem_append_right _
      (Finset.mem_toList.mpr (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)))) _
      (src.storage _ _ rd)
  intro line hit
  refine a.content _ mem ne _ ?_ _ (src.lines _ hit)
  rcases hit with lo|hi
  · simp [contentKeys,show y.lo.line = some line from lo]
  simp [contentKeys,show y.hi.line = some line from hi]

theorem reverse (a : Preserved h g rows z) (mem : y ∈ rows) (ne : y ≠ z)
    (src : ClosedSite x h y) : ClosedSite x g y := by
  apply closed_transfer src
  intro j hit
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (content_live src hit)
  exact (a.content _ mem ne _ hit _ rd).trans rd.symm

theorem exterior (a : Enclosed w t) (keep : Preserved t.heap g w.sites z) :
    Contains w.o g ∧ Contains (w.ext ∪ f) g := by
  obtain ⟨rest,core,split,frame,keys,_⟩ := a.frame
  constructor
  · intro j r rd
    apply keep.outside _ _ _ (split.read rd)
    intro m
    have inner : j ∈ core := Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr m)
    exact split.sep _ (Finmap.mem_of_lookup_eq_some rd)
      (Finmap.mem_of_lookup_eq_some (frame.read (Finmap.mem_iff.mp inner).choose_spec))
  intro j r rd
  apply keep.outside _ _ _ ((swapSplit split).read ((swapSplit frame).read rd))
  intro m
  exact frame.sep _ (Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr m))
    (Finmap.mem_of_lookup_eq_some rd)

end Preserved

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
