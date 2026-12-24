module
public import DCH.Unified.Merger.TwoPhaseEngine.RayBill
public import DCH.Unified.Merger.TwoPhaseEngine.ContinueRay
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay CertRefine Direct DisjointCoreTwoPhase.Scan
open scoped Classical

variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {v u : Loc} {pre us : List Loc}

variable {vs : List Loc}

structure Surface (x : Data) (sd back : Bool) (τ : Params) (c : PointCertificate S T G)
    (d : Line) : Prop where
  roof : ∀ w ∈ x.lane sd, let y := sample x sd back w
    CorrectSign τ d y ∧ y.eval τ ∈ clippedRegion (upperClosure T) G ∧
    ahead back (w.eval τ) (y.eval τ)
  wall : ∀ w, IsEnd x sd back w → ahead back c.origin (w.eval τ) →
    side d (sample x sd back w) = true → Scan.Bracket τ back d w none c
  face : ∀ v u, Stops x sd back d v u → ahead back c.origin (u.eval τ) →
    (v.shortcut = none ∧ ahead (!back) c.origin (v.eval τ) ∨
      side d (sample x sd back v) = true) →
    ∃ a b, Selected x sd back u a b ∧ (u.shortcut = none → v = (if back then b else a)) ∧
      Scan.Bracket τ back d a (some b) c

theorem Surface.exterior (surf : Surface x sd back τ c j.line)
    (setup : Setup x sd τ f c j back) (pin : PinnedLane x f sd) (clearRows : PinnedLane.Explicit x f sd)
    (eq : ColumnRay.order back (x.lane sd) = pre ++ v :: u :: us)
    (start : v.shortcut = none ∧ ahead (!back) c.origin (v.eval τ) ∨
      side j.line (sample x sd back v) = true)
    (seq : ColumnRay.order back vs = u :: us) (ord : vs.Pairwise (Scan.Before τ))
    (dir : ∀ w ∈ vs, ahead back c.origin (w.eval τ)) :
    ∃ out, ExteriorRay x sd τ f c (full j) back u vs out ∧ WallOn x sd out := by
  have mem (w : Loc) : w ∈ vs ↔ w ∈ u :: us := by
    rw [←seq];cases back <;> simp [ColumnRay.order]
  have sub (w) (mw : w ∈ vs) : w ∈ x.lane sd := by
    suffices w ∈ ColumnRay.order back (x.lane sd) by cases back <;> simpa [ColumnRay.order] using this
    rw [eq];exact List.mem_append_right _ (.tail _ ((mem _).mp mw))
  have bill := pinned_tests setup (vs:=vs) (fun w m =>
    let h := surf.roof _ (sub _ m)
    ⟨h.1,h.2.1,dir _ m,h.2.2⟩) ord
  have ts : samples x sd back vs = points x sd back (u::us) := by
    rw [←seq];cases back <;> simp [ColumnRay.order,samples,points]
  have path := step_path pin clearRows eq
  have last := last_test pin clearRows (d:=j.line) (start:=v) eq (.inl rfl) .nil .nil
  have ne : samples x sd back vs ≠ [] := by simp [ts,points]
  rw [←ts] at path
  dsimp only at last
  rw [←ts] at last
  rcases last with ⟨w,mw,ending,pos,i,bit⟩ | ⟨a,w,mw,stop,prev,i,bit⟩
  · have lane := sub _ ((mem _).mpr mw)
    obtain ⟨_,_,e⟩ := List.append_of_mem lane
    obtain ⟨_,rd,_,cache,_⟩ := pin.links _ _ _ e
    refine ⟨record j.line w none none,⟨ne,path,bill,w,none,none,⟨?_,by simp,
      .inl (surf.wall _ ending (dir _ ((mem _).mpr mw)) pos)⟩,rfl⟩,?_⟩
    · change Impact f back (lastAt _ _ (rayLine j.line) _ _ _) (exit (rayLine j.line) _ _) _ _ _
      rw [i,bit];exact .wall rd cache
    simpa [WallOn,record] using lane
  obtain ⟨l,r,sel,near,br⟩ := surf.face _ _ stop (dir _ ((mem _).mpr mw))
    (prev.elim (fun h => h.symm ▸ start) Or.inr)
  obtain ⟨rt,hit,orient⟩ := stop.1.impact pin clearRows sel near
  refine ⟨record j.line l (some r) rt,⟨ne,path,bill,l,some r,rt,⟨?_,?_,.inl br⟩,rfl⟩,
    by simp [WallOn,record]⟩
  · change Impact f back (lastAt _ _ (rayLine j.line) _ _ _) (exit (rayLine j.line) _ _) _ _ _
    rw [i,bit];exact hit
  simpa using orient

end DCH.Unified.Merger.TwoPhaseEngine.Wing
