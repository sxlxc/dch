module
public import DCH.Unified.Merger.TwoPhaseEngine.Thread
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical


open CutList DCH.Unified.JoinDelete
open GuardWindowBridge Schedule DisjointCoreBack
open DisjointCoreTwoPhase.Engine
variable {g h frame : Heap} {sta edit : List SiteData} {z : SiteData}

/-- The final header includes the two spine fields. All other fields
and all associated records still have their published values. -/
structure LinkedSite (h : Heap) (z : SiteData) : Prop where
  header : ∃ p q l r, h.lookup z.addr = some (siteRow z p q l r)
  low : h.lookup z.lo.addr = some (boundRow z.lo)
  high : h.lookup z.hi.addr = some (boundRow z.hi)
  lines : ∀ l, l ∈ z.lo.line ∨ l ∈ z.hi.line → h.lookup l.addr = some (lineRow l)
  tree : CertRefine.Seed.Contains z.storage h
  closed : z.closed = true
  splitter : ∃ c, SplitterFast.fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage

theorem LinkedSite.mono (a : LinkedSite h z) (sub : CertRefine.Seed.Contains h g) :
    LinkedSite g z := by
  obtain ⟨p,q,l,r,lk⟩ := a.header
  exact ⟨⟨p,q,l,r,sub _ _ lk⟩,sub _ _ a.low,sub _ _ a.high,fun l m => sub _ _ (a.lines l m),
    fun _ _ rd => sub _ _ (a.tree _ _ rd),a.closed,a.splitter⟩

theorem Links.mono {rows} (a : Links h rows) (sub : CertRefine.Seed.Contains h g) :
    Links g rows := by
  intro pre z post eq
  obtain ⟨row,lk,rest⟩ := a pre z post eq
  exact ⟨row,sub _ _ lk,rest⟩

private theorem plain (z : SiteData) (p q a b : Word) (j : Fin 10)
    (l : j ≠ 7) (r : j ≠ 8) :
    siteRow z p q .nil .nil .nil j = siteRow z p q a b .nil j := by
  fin_cases j <;> simp [siteRow] at l r ⊢

theorem linked_site (a : Clean g z) (m : z ∈ sta ++ edit)
    (nd : ((sta ++ edit).flatMap SiteData.ids).Nodup)
    (mask : SpineCore.Mask g h (changes sta edit))
    (away : ∀ i ∉ (sta++edit).map SiteData.addr, h.lookup i = g.lookup i) :
    LinkedSite h z := by
  have fixed (i) (hit : i ∈ contentKeys z) : h.lookup i = g.lookup i := by
    apply away
    intro near
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp near
    have dis := (List.nodup_append.mp ((split_all _).nodup_iff.mp nd)).2.2
    exact dis _ (List.mem_flatMap.mpr ⟨w,mw,by simp [controlKeys]⟩) _
      (List.mem_flatMap.mpr ⟨z,m,hit⟩) rfl
  obtain ⟨p,q,lk⟩ := a.header
  obtain ⟨row,rd,fields⟩ := mask.rows _ _ lk
  have same (j : Fin 10) (l : j ≠ 7) (r : j ≠ 8) : row j = siteRow z p q .nil .nil .nil j := by
    apply (fields j).resolve_right
    rintro ⟨_,_,_,patch,hit,_,choice⟩
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hit
    exact choice.elim l r
  refine ⟨⟨p,q,row 7,row 8,rd.trans (congrArg some ?_)⟩,
    (fixed _ (by simp [contentKeys])).trans a.low,(fixed _ (by simp [contentKeys])).trans a.high,
    ?_,?_,a.suspended.1,a.suspended.2⟩
  · funext j
    by_cases l : j = 7
    · subst j; rfl
    by_cases r : j = 8
    · subst j; rfl
    rw [same j l r]
    exact plain _ _ _ _ _ j l r
  · intro l hit
    refine (fixed _ ?_).trans (a.lines _ hit)
    rcases hit with lo|hi
    · simp [contentKeys,show z.lo.line = some l from lo]
    simp [contentKeys,show z.hi.line = some l from hi]
  intro i r read
  exact (fixed _ (List.mem_append_right _ (Finset.mem_toList.mpr
    (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some read))))).trans (a.tree _ _ read)

end DCH.Unified.Merger.TwoPhaseEngine
