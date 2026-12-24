module

public import DCH.Merger.PayloadProbe
import Mathlib.Tactic

/-! The adaptive refinement on stored vertex records. The trace records
the exact color search, both numerical contacts of a reversal, all
endpoint pops and every saved bracket returned by a positive-width site. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray
open scoped Classical
variable {S T U : Finset Point} {H : Finset Shortcut}
local notation "End" => SiteEnd S T H
local notation "Row" => SiteInput S
local notation "C" => PointCertificate S T H

inductive StoredBand (S T : Finset Point) (H : Finset Shortcut)
  | normal (p q : SiteEnd S T H) (s : PayloadState S)
  | inverted (e f : EdgeEquality S T H)

def StoredBand.band : StoredBand S T H → Band S T H
  | .normal p q _ => .normal p q
  | .inverted e f => .inverted e f

def SiteEnd.names : End → List C | .selected c => [c] | .equality _ => []

def StoredBand.names : StoredBand S T H → List C
  | .normal p q _ => p.names++q.names
  | .inverted _ _ => []

def StoredBand.credit : StoredBand S T H → ℕ
  | .normal _ _ s => s.credit
  | .inverted _ _ => 0

inductive PayloadRun (W : EdgeWindows S U) : (p q : End) → (s : PayloadState S) → List (StoredBand S T H) → ℕ → Prop
  | zero (eq : p.point.1=q.point.1) : PayloadRun W p q s [] 0
  | suspend (f : PayloadQuery s p q) (a : PayloadPause f) (ord : p.Ordered q)
      (rows : SliceRows p.point q.point s.rows) :
      PayloadRun W p q s [.normal p q a.saved] f.answer.2
  | select (f : PayloadQuery s p q) (a : PayloadPivot f) (c : C) (origin : c.origin=a.row.p)
      (leftOrdered : p.Ordered (.selected c)) (rightOrdered : (SiteEnd.selected c).Ordered q)
      (left : PayloadRun W p (.selected c) (.fresh a.left) F m)
      (right : PayloadRun W (.selected c) q (.fresh a.right) G n) :
      PayloadRun W p q s (F++G) (m+n+f.answer.2)
  | invert (f : PayloadQuery s p q) (a : PayloadPivot f) (e g : EdgeEquality S T H)
      (found : Discovered W p.point.1 a.row.p.1 q.point.1 e g)
      (left : PayloadRun W p (.equality e) (.fresh (trimSlice .high e.point.1 a.left).1) F m)
      (right : PayloadRun W (.equality g) q (.fresh (trimSlice .low g.point.1 a.right).1) G n) :
      PayloadRun W p q s (F ++ .inverted e g :: G) (m+n+f.answer.2+(trimSlice .high e.point.1 a.left).2+(trimSlice .low g.point.1 a.right).2)

theorem refinePayload (W : EdgeWindows S U) (p q : End) (s : PayloadState S)
    (rows : SliceRows p.point q.point s.rows) (ord : MayRefine p q)
    (model : RoofSite S T U H p.point.1 q.point.1) (query : PayloadQuery s p q) :
    ∃ bands work, PayloadRun W p q s bands work := by
  rcases ord with eq | ord
  · exact ⟨[],0,.zero eq⟩
  rcases query.dichotomy with ⟨pause⟩ | ⟨a⟩
  · obtain ⟨pause⟩ := pause
    exact ⟨_,_,.suspend query pause ord rows⟩
  obtain ⟨a⟩ := a
  obtain ⟨pos,free,leftRows,rightRows⟩ := a.geometry rows
  have vertex := a.row.ray.vertex
  rcases model.invert_or_select vertex (Ioo_subset_Icc_self pos) with inner | inv
  · obtain ⟨c,origin,sepL,sepR⟩ := p.select_pivot q a.row (Ioo_subset_Icc_self pos) free.1 free.2 inner
    have eqx := congrArg Prod.fst origin
    have lr : SliceRows p.point (SiteEnd.selected c).point a.left := by simpa [SiteEnd.point,origin] using leftRows
    have rr : SliceRows (SiteEnd.selected c).point q.point a.right := by simpa [SiteEnd.point,origin] using rightRows
    have decL := pending_decreases vertex pos le_rfl (b:=q.point.1) (r:=c.origin.1) (eqx ▸ pos.2.le) (.inr eqx.le)
    have decR := pending_decreases vertex pos (l:=c.origin.1) (eqx ▸ pos.1.le) le_rfl (.inl eqx.symm.le)
    obtain ⟨F,m,l⟩ := refinePayload W p (.selected c) (.fresh a.left) lr (.inr sepL)
      (model.restrict le_rfl sepR.1.le) (.fresh lr)
    obtain ⟨G,n,r⟩ := refinePayload W (.selected c) q (.fresh a.right) rr (.inr sepR)
      (model.restrict sepL.1.le le_rfl) (.fresh rr)
    exact ⟨_,_,.select query a c origin sepL sepR l r⟩
  · let x := a.row.p.1
    have el := model.endpoint_height p ⟨le_rfl,ord.1.le⟩
    have er := model.endpoint_height q ⟨ord.1.le,le_rfl⟩
    obtain ⟨z,t,scanL,scanR,meetL,meetR,al,br,strict,_⟩ := discoverInvertedStreak
      (upperChain_increasing S) (upperChain_increasing U) (Ioo_subset_Icc_self pos)
      (W p.point.1 x).1 (W p.point.1 x).2 (W x q.point.1).1 (W x q.point.1).2
      (fun z h => ⟨model.innerSpan z h,model.span h⟩) el er inv
    obtain ⟨e,he⟩ := (model.restrict le_rfl pos.2.le).equality_record meetL
    obtain ⟨g,hg⟩ := (model.restrict pos.1.le le_rfl).equality_record meetR
    subst z t
    have found : Discovered W p.point.1 x q.point.1 e g :=
      ⟨scanL,scanR,⟨meetL.1.1,al⟩,⟨br,meetR.1.2⟩,strict⟩
    have lr : SliceRows p.point (SiteEnd.equality e).point (trimSlice .high e.point.1 a.left).1 :=
      leftRows.trimHigh e.point al.le
    have rr : SliceRows (SiteEnd.equality g).point q.point (trimSlice .low g.point.1 a.right).1 :=
      rightRows.trimLow g.point br.le
    have canL : MayRefine p (.equality e) := by
      rcases meetL.1.1.eq_or_lt with eq|lt
      · exact .inl eq
      · exact .inr ⟨lt,by cases p <;> trivial⟩
    have canR : MayRefine (.equality g) q := by
      rcases meetR.1.2.eq_or_lt with eq|lt
      · exact .inl eq
      · exact .inr ⟨lt,by cases q <;> trivial⟩
    have decL := pending_decreases vertex pos le_rfl (r:=e.point.1) (al.trans pos.2).le (.inr al.le)
    have decR := pending_decreases vertex pos (l:=g.point.1) (pos.1.trans br).le le_rfl (.inl br.le)
    obtain ⟨F,m,l⟩ := refinePayload W p (.equality e) (.fresh _) lr canL
      (model.restrict le_rfl (al.trans pos.2).le) (.fresh lr)
    obtain ⟨G,n,r⟩ := refinePayload W (.equality g) q (.fresh _) rr canR
      (model.restrict (pos.1.trans br).le le_rfl) (.fresh rr)
    exact ⟨_,_,.invert query a e g found l r⟩
termination_by (pendingVertices S p.point.1 q.point.1).card
decreasing_by all_goals assumption

end DCH.Merger
