module

public import DCH.Merger.ReestablishGapRows
import Mathlib.Tactic

/-! Resume the actual three-block gap from an earlier replacement after its
selected endpoint or a candidate changes a ray. Only the keys, extents and
old geometric coverage are used to validate the new monotone oracle. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay TreeSplitter OracleArray
open scoped Classical
variable {S V T : Finset Point} {K : Finset Shortcut} {v : SpliceView} {l r : Point} {d : Bool}
local notation "C" => PointCertificate V S K
local notation "New" => PointCertificate T S K
local notation "D" => discretize S K

structure GapResume {xs : List ℝ} (closed : SplitterJoin.Closed xs) (p q : New) (tab : CandidateTable T) (full : Slice (SiteInput T)) where
  read : ℝ→SiteInput T
  keys : xs=siteKeys T p.origin q.origin
  candidates : SiteRows read p.origin q.origin xs
  rows : SliceRows p.origin q.origin full
  frame : CandidateFrame tab p.origin q.origin full
  added : List New
  calls : ℕ
  execution : Refines read p q xs (.joined closed) added calls
  account : ResumedRepair (p:=p) (q:=q) (read:=read) closed (SplitterJoin.blockPotential closed.blocks+4*full.size+20) tab full

theorem ReverseWing.resume_gap {p q : C} {p' q' : New} (w : ReverseWing v V T l r d)
    (hp : OnWing (d:=d) (l:=l) (r:=r) p.origin.1) (hq : OnWing (d:=d) (l:=l) (r:=r) q.origin.1)
    (pp : p.origin=p'.origin) (qq : q.origin=q'.origin) {read : ℝ→SiteInput V} (s : GapState read p q)
    (closed : SplitterJoin.Closed s.keys) (suspended : s.splitter=.joined closed) (sep : p.right.1<q.left.1)
    {oldTab : CandidateTable V} (prev : Slice (SiteInput V)) (rows : SliceRows p.origin q.origin prev)
    (frame : CandidateFrame oldTab p.origin q.origin prev) (keys : s.keys=prev.items.map (fun a => a.p.1)) (tab : CandidateTable T)
    (old : RoofSite V S D K p.origin.1 q.origin.1) (model : RoofSite T S D K p'.origin.1 q'.origin.1)
    (gp : GeneralPosition (V∪S : Finset Point)) (dis : Disjoint V S) (cuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (shrunk : upperClosure T⊆upperClosure V) :
    let full := rebase (v:=v) (d:=d) tab prev
    Nonempty (GapResume closed p' q' tab full) := by
  let full := rebase (v:=v) (d:=d) tab prev
  have sep' := (inner_replace_extents p p' pp shrunk).2.trans_lt (sep.trans_le (inner_replace_extents q q' qq shrunk).1)
  have width := p.origin_mem.2.trans_lt (sep.trans_le q.origin_mem.1)
  obtain ⟨rnew,fnew,eq,_⟩ := w.rebase_closed prev rows frame hp hq width.le tab
  have rr : SliceRows p'.origin q'.origin full := pp ▸ qq ▸ rnew
  have ff : CandidateFrame tab p'.origin q'.origin full := pp ▸ qq ▸ fnew
  have keyMap := congrArg (List.map Prod.fst) eq
  simp only [List.map_map,Function.comp_def] at keyMap
  have shape := congrArg (List.map Prod.fst) rr.points
  rw [closedPart_keys] at shape
  simp only [List.map_map,Function.comp_def] at shape
  have current : s.keys=siteKeys T p'.origin q'.origin := keys.trans (keyMap.symm.trans shape)
  let input : SiteInput T := ⟨p'.origin,p'.rays⟩
  let get := chainRecord T input
  have next : SiteRows get p'.origin q'.origin s.keys := current ▸ siteKeys_rows input _ _
  obtain ⟨arc,_,_,_⟩ := gap_archive s sep prev rows frame
  have ident (x : ℝ) (m : x∈s.keys) : (read x).p=(get x).p := by
    let a := get x
    have ax : a.p.1=x := next.key x m
    have pos := s.rows.extent x m
    have mem : a.p∈closedPart (UpperChain T) p.origin.1 q.origin.1 := List.mem_filter.mpr ⟨mem_upperChain.mpr a.ray.vertex,decide_eq_true (ax ▸ pos)⟩
    rw [w.closed_part _ _ hp hq] at mem
    have same := s.rows.lookup (mem_upperChain.mp (List.mem_filter.mp mem).1) (ax ▸ pos)
    rw [ax] at same
    exact same
  have covered (x : ℝ) (m : x∈s.keys) : (read x).p∈interior (clippedRegion (upperClosure S) K) :=
    anchor_inside arc old gp dis cuts (read x).ray.vertex (by rw [s.rows.key x m]; exact s.rows.extent x m)
  obtain ⟨c,bits⟩ := next.coloring p' q'
  have shrink (i : ℕ) (hi : i<s.keys.length) : (i+1≤c.redEnd.val → i+1≤closed.colors.redEnd.val) ∧
      (c.beforeBlue.val < i+1 → closed.colors.beforeBlue.val < i+1) := by
    let x := s.keys[i]
    have hit := List.getElem_mem hi
    have law := SameSourceEnd.test_shrinks (.selected p p' pp) (.selected q q' qq) shrunk (read x) (get x) (ident x hit) (covered x hit)
    simp only [SiteEnd.redExit,SiteEnd.blueExit,siteRed,siteBlue,Option.mem_def,Option.some.injEq,exists_eq_left'] at law
    have prev := s.colors i hi
    rw [suspended] at prev
    have curr := bits i hi
    obtain ⟨pr,pb⟩ := Prod.mk.inj prev
    obtain ⟨cr,cb⟩ := Prod.mk.inj curr
    have decode {a b : Prop} [Decidable a] [Decidable b] (eq : decide a=decide b) : a↔b := by simpa only [decide_eq_decide] using eq
    exact ⟨fun h => (decode pr).mpr (law.1 ((decode cr).mp h)),fun h => (decode pb).mpr (law.2 ((decode cb).mp h))⟩
  have hm : closed.colors.Shrinks c := by
    have one := c.redEnd.isLt
    have two := closed.colors.beforeBlue.isLt
    constructor
    · by_contra! bad
      have := (shrink closed.colors.redEnd.val (by omega)).1 (by omega)
      omega
    · by_contra! bad
      have := (shrink c.beforeBlue.val (by omega)).2 (by omega)
      omega
  obtain ⟨a,n,run⟩ := refineInterior p' q' s.keys (.joined closed) next sep' (fun x m => ident x m ▸ covered x m) c bits hm
  exact ⟨⟨get,current,next,rr,ff,a,n,run,run.resume_arms closed model tab full rr ff current next _ le_rfl⟩⟩

end DCH.Merger.Historical
