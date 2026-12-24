module

public import DCH.Merger.ReestablishAnchorColors
import Mathlib.Tactic

/-! Resume an archived splitter at a selected replacement anchor. The
row set of its outward cell is unchanged, while its test bits can shrink.
Open cells keep their unsplit row credit. A closed cell keeps its charged
cursor, including every previously completed search step. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set OracleArray Overlay TreeSplitter
open scoped Classical
variable {S V T : Finset Point} {G : Finset Shortcut} {tab : CandidateTable V}
local notation "Old" => SiteEnd V S G
local notation "New" => SiteEnd T S G
local notation "D" => discretize S G

structure AnchorQuery (tab : CandidateTable T) (p q : New) (full : Slice (SiteInput T)) where
  start : PayloadState T
  source : start.rows=full
  query : PayloadQuery start p q
  openStart : OpenStart start p q

/-- Open intervals start at the first comparison. On a closed interval
the complete cursor including earlier comparisons is reused unchanged. -/
def ReusesSearch (p q : Old) (old : PayloadState V) (full : Slice (SiteInput T))
    (start : PayloadState T) : Prop :=
  match p,q with
  | .selected _,.selected _ =>
    ∃ size : full.size=old.rows.size,
      let next := searchCast size old.old old.state
      start=⟨full,next.1,next.2⟩
  | _,_ => start=.fresh full

theorem anchor_query {p q : Old} {p' q' : New} (u : SameSourceEnd p p') (v : SameSourceEnd q q')
    (arc : Archived tab p q) {rows : CandidateTable T} (full : Slice (SiteInput T)) (rr : SliceRows p'.point q'.point full)
    (keys : full.items.map SiteInput.p=arc.saved.rows.items.map SiteInput.p) (size : full.size=arc.saved.rows.size)
    (model : RoofSite V S D G p.point.1 q.point.1) (gp : GeneralPosition (V∪S : Finset Point)) (dis : Disjoint V S)
    (cuts : ∀ h∈G, h.Local (upperClosure V) (upperClosure S)) (shrunk : upperClosure T⊆upperClosure V) :
    ∃ job : AnchorQuery rows p' q' full, ReusesSearch p q arc.saved full job.start ∧ job.start.credit=arc.cell.energy := by
  have rowBank : sliceCredit full=sliceCredit arc.saved.rows := by simp only [sliceCredit,Slice.credit,size]
  let fresh {x y : New} (all : SliceRows x.point y.point full) :=
    (⟨.fresh full,rfl,.fresh all,fun _ => rfl⟩ : AnchorQuery rows x y full)
  cases u with
  | equality e f ef =>
    cases v <;> exact ⟨fresh rr,rfl,rowBank⟩
  | selected a a' aa =>
    cases v with
    | equality => exact ⟨fresh rr,rfl,rowBank⟩
    | selected b b' bb =>
      let lifted := searchCast size arc.saved.old arc.saved.state
      have law := searchCast_spec size arc.saved.old arc.saved.state
      let start : PayloadState T := ⟨full,lifted.1,lifted.2⟩
      obtain ⟨color,bits⟩ := rr.colors (p:=.selected a') (q:=.selected b')
      have bit (i : ℕ) (hi : i<full.size) : (i+1≤color.redEnd.val → i+1≤lifted.1.redEnd.val) ∧
          (color.beforeBlue.val < i+1 → lifted.1.beforeBlue.val < i+1) := by
        have oi : i<arc.saved.rows.size := size ▸ hi
        let ar := arc.saved.rows.get i oi
        let br := full.get i hi
        have eq := congrArg (fun xs => xs[i]?) keys
        simp only [List.getElem?_map,List.getElem?_eq_getElem (show i<full.items.length by simpa using hi),List.getElem?_eq_getElem (show i<arc.saved.rows.items.length by simpa using oi),Option.map_some,Option.some.injEq] at eq
        have same : ar.p=br.p := by simpa only [full.atIndex i hi,arc.saved.rows.atIndex i oi] using eq.symm
        have mem : ar∈arc.saved.rows.items := by dsimp only [ar]; rw [←arc.saved.rows.atIndex]; apply List.getElem_mem
        have inside := anchor_inside arc model gp dis cuts ar.ray.vertex (arc.valid.1.contained _ mem)
        have shrink := SameSourceEnd.test_shrinks (.selected a a' aa) (.selected b b' bb) shrunk ar br same inside
        obtain ⟨r,b⟩ := Prod.mk.inj ((br.test_eq _ _).symm.trans (bits i hi))
        have oldTest := (ar.test_eq _ _).symm.trans (arc.valid.2.2.1 i oi)
        have rep : (decide (siteRed _ ar),decide (siteBlue _ ar))=lifted.1.inspect (i+1) := oldTest.trans (law.1 _).symm
        obtain ⟨r',b'⟩ := Prod.mk.inj rep
        simp only [decide_eq_decide] at r b r' b'
        exact ⟨fun h => r'.mp (shrink.1 (r.mpr h)), fun h => b'.mp (shrink.2 (b.mpr h))⟩
      have shrink : lifted.1.Shrinks color := by
        have one := color.redEnd.isLt
        have two := lifted.1.beforeBlue.isLt
        constructor
        · by_contra! bad
          have h := (bit lifted.1.redEnd.val (by omega)).1 (by omega)
          omega
        · by_contra! bad
          have h := (bit color.beforeBlue.val (by omega)).2 (by omega)
          omega
      let job : AnchorQuery rows (.selected a') (.selected b') full := ⟨start,rfl,⟨color,bits,shrink⟩,by simp [OpenStart,SiteEnd.redExit,SiteEnd.blueExit]⟩
      refine ⟨job,⟨size,rfl⟩,?_⟩
      change sliceCredit full-searchSpent lifted.2.moves=sliceCredit arc.saved.rows-searchSpent arc.saved.state.moves
      rw [rowBank,law.2.2]

end DCH.Merger.Historical
