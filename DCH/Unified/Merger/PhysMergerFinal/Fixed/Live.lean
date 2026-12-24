module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Current
import Mathlib.Tactic

/-! The current endpoint is a certificate at exactly the old point.
A selected endpoint may change its facing descriptor. An equality
retains both stored lines. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value low high : Word}

variable {y : SiteData}

namespace Fixed

def Checked (w : Work root I J K G u b flip p xs h f s out)
    (z : SiteData) (east : Bool) (y : SiteData) :=
  ((boundary z east).kind = .equality ∧ y = z) ∨
  ((boundary z east).kind = .established ∧ ∃ line, (boundary z east).line = some line ∧
    let rows := w.lo :: (w.vs ++ [w.hi])
    ((y = z ∧ ∀ a d, pair rows a d → Safe w.data b line east a d ≠ true) ∨
      ∃ a d, pair rows a d ∧ Safe w.data b line east a d = true ∧ y = revised z east line a d))

theorem Checked.other (check : Checked w z east y) :
    boundary y (!east) = boundary z (!east) := by
  rcases check with ⟨_,rfl⟩|⟨_,_,_,⟨rfl,_⟩|⟨_,_,_,_,rfl⟩⟩ <;> cases east <;> rfl

theorem Checked.kind (check : Checked w z east y) :
    (boundary y east).kind = (boundary z east).kind := by
  rcases check with ⟨_,rfl⟩|⟨kind,_,_,⟨rfl,_⟩|⟨_,_,_,_,rfl⟩⟩
  · rfl
  · rfl
  rw [kind];cases east <;> rfl

theorem Checked.vertex (check : Checked w z east y) :
    (boundary y east).vertex = (boundary z east).vertex := by
  rcases check with ⟨_,rfl⟩|⟨_,_,_,⟨rfl,_⟩|⟨_,_,_,_,rfl⟩⟩ <;> cases east <;> rfl

theorem Checked.selected (check : Checked w z east y) :
    ∀ᶠ τ in levels,
    let S := ((painted τ J G).side (!b)).toFinset
    let V := ((painted τ I K).side b).toFinset
    let T := ((painted τ J G).side b).toFinset
    let H := w.x.family τ b
    ∀ (c : PointCertificate S V H) (q : PointCertificate S T H),
      (boundary z east).matches τ east (.selected c) → c.origin = q.origin →
      (boundary y east).matches τ east (.selected q) := by
  rcases check with ⟨kind,_⟩|⟨_,line,stored,action⟩
  · filter_upwards with τ
    intro S V T H c q start _
    exact (absurd (kind.symm.trans start.1) (by decide))
  have pin := front_pinned w.post (fun _ _ rd => rd) b
  obtain ⟨cut,_⟩ := w.slice (fun _ _ rd => rd)
  filter_upwards [w.ordered,w.post.model.exact,precise line w.data b] with τ ready geo sg
  intro S V T H c q start same
  obtain ⟨input,_⟩ := ready
  obtain ⟨g,_,own⟩ := geo b
  obtain ⟨kind,vertex,line',m,edge,org,hit⟩ := start
  obtain rfl := Option.some.inj (stored.symm.trans m)
  have origin : (DisjointCoreCreate.Anchors.endpoint east line.a line.b).eval τ = q.origin := by
    cases east <;> exact org.trans same
  have chain : ChainAt (w.data.lane b) τ T := input.chains b
  rcases action with ⟨rfl,none⟩|⟨a,d,seq,yes,rfl⟩
  · have eq : facing c east = facing q east := by
      by_contra diff
      obtain ⟨on_,inside⟩ := moving same input.fr.shrink diff
      obtain ⟨mid,height⟩ := damage input.fr.edit input.fr.left input.fr.right inside on_
      obtain ⟨a,d,seq,raw,span,meet⟩ := slice chain cut mid height
      have ma : a ∈ w.data.lane b := by
        obtain ⟨i,j,e⟩ := cut
        have hx := (w.slice_edge chain seq).1
        simp at hx; simp [e];tauto
      have md : d ∈ w.data.lane b := by
        obtain ⟨i,j,e⟩ := cut
        have hx := (w.slice_edge chain seq).2.1
        simp at hx; simp [e];tauto
      have sw := ray_switch input.fr.gp input.fr.dis edge origin raw span meet
      exact none a d seq ((selected_iff pin own g.valid g.region sg ma md edge origin raw).mpr ⟨sw,meet⟩)
    exact ⟨kind,vertex.trans same,line,stored,edge,org.trans same,
      (show line.exitAt τ (facing q east) from eq ▸ (show line.exitAt τ (facing c east) from hit))⟩
  have order : ∃ pre post, w.data.lane b = pre ++ a :: d :: post := by
    obtain ⟨pre,post,path⟩ := cut
    have shape : w.data.lane b = pre ++ (w.lo :: (w.vs ++ [w.hi])) ++ post := by simp [path]
    obtain ⟨x,y,e⟩ := seq
    exact ⟨pre++x,y++post,by rw [shape,e];simp⟩
  have adj := DisjointCoreCreate.Bridge.Consecutive.eval (p:=a) (q:=d) order chain.order
  obtain ⟨i,j,path⟩ := order
  obtain ⟨sw,meet⟩ := (selected_iff pin own g.valid g.region sg
    (by simp [path]) (by simp [path]) edge origin adj).mp yes
  have geom : DisjointCoreTwoPhase.Scan.Geometry τ z east line a (some d) q :=
    ⟨edge,vertex.trans same,origin,contact edge.2.2.1 adj.2.2.1 meet sw⟩
  exact geom.matches

end Fixed

theorem Work.Decides.current (flag : w.Decides z east value)
    (nz : value ≠ .nil) (checked : Fixed.Checked w z east y) :
    ∀ᶠ τ in levels,
    let S := ((painted τ J G).side (!b)).toFinset
    let V := ((painted τ I K).side b).toFinset
    let T := ((painted τ J G).side b).toFinset
    let H := w.x.family τ b
    ∀ i : SiteEnd S V H, (boundary z east).matches τ east i →
      ∃ e : SiteEnd S T H, (boundary y east).matches τ east e ∧ e.point = i.point := by
  filter_upwards [w.ordered,flag,checked.selected,Fixed.side_triples I J K G b] with τ ready bit sel triples
  intro S V T H i before
  obtain ⟨input,_⟩ := ready
  obtain ⟨j,old,⟨upd⟩⟩ := bit.1
  have e : i = j := SiteEnd.column_injective
    (Cursor.same_column input.fr.oldGP input.fr.oldDis input.fr.oldGP input.fr.oldDis before old)
  subst i
  have zero := (bit.2 j old).2 upd
  rw [ite_eq_right nz] at zero
  cases upd with
  | selected c r =>
    cases r with
    | inverted => cases zero
    | retains q same => exact ⟨.selected q,sel c q before same,same.symm⟩
  | lost => cases zero
  | equality c d same =>
    have kind := before.1
    rcases checked with ⟨_,rfl⟩|⟨bad,_⟩
    · have valid := (Fixed.equality_iff input.fr.oldGP input.fr.oldDis triples input.fr.shrink
        kind before (.equality c d same)).mpr zero
      obtain ⟨e,match_⟩ := (Cursor.reusable_iff input.fr.oldGP input.fr.oldDis input.fr.gp
        input.fr.dis before (.equality c d same)).mp valid
      exact ⟨e,match_,(Cursor.same_point (Cursor.same_column input.fr.oldGP input.fr.oldDis
        input.fr.gp input.fr.dis before match_)).symm⟩
    exact (absurd (kind.symm.trans bad) (by decide))

end DCH.Unified.Merger.PhysMergerFinal.Start
