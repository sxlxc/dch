module

public import DCH.Unified.Merger.SymbolicBridge
public import DCH.Merger.TiePublic
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine.PerturbBridge
open DCH.Merger PerturbCmp Filter
open scoped Classical

def guardPt (l : Tie.Layer) (e : Bool) : TaggedPoint :=
  ⟨(0,0), .boundary ⟨l,e⟩⟩

def wrap (l : Tie.Layer) (xs : List TaggedPoint) :=
  guardPt l false :: (xs ++ [guardPt l true])

def west (I : Inputs) :=
  wrap .outer (wrap .inner (I.left.map fun p => ⟨p,.left⟩))

def east (I : Inputs) :=
  wrap .hidden (wrap .gate (I.right.map fun p => ⟨p,.right⟩))

def evaluated (t : Params) (I : Inputs) : Inputs :=
  ⟨(west I).map (TaggedPoint.eval t), (east I).map (TaggedPoint.eval t)⟩

def decode (xs : List TaggedPoint) :=
  (SymbolicBridge.visibleReportSym xs).map TaggedPoint.pt

def delta (xs ys : List TaggedPoint) :=
  (decode ys).filter fun p => decide (p ∉ decode xs)

theorem pool {I : Inputs} {U : Finset Point} (sub : I.points ⊆ U) :
    ∀ p ∈ west I ++ east I, p ∈ activePool U := by
  intro p hp
  simp only [west,east,wrap,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map] at hp
  rcases hp with (rfl | (rfl | (⟨q,hq,rfl⟩ | rfl)) | rfl) |
    (rfl | (rfl | (⟨q,hq,rfl⟩ | rfl)) | rfl)
  all_goals first
    | exact mem_activePool_boundary U _
    | exact mem_activePool_left (sub (Tie.side_in (d:=false) hq))
    | exact mem_activePool_right (sub (Tie.side_in (d:=true) hq))

theorem paint {U : Finset Point} (t : Params) (I : Inputs)
    (C : Tie.Coding U) (hc : C.send = Tie.image t.2) :
    evaluated t I = C.paint ∅ ((Tie.guards t.1).pad I) := by
  simp [evaluated,west,east,wrap,guardPt,Tie.Coding.paint,Tie.Coding.cell,Tie.mark,
    Rim.Frame.pad,Rim.Frame.left,Rim.Frame.right,Rim.Ends.wrap,List.map_map,
    Function.comp_def,hc,TaggedPoint.eval,boundaryLevel,Tie.Boundary.pick,Tie.Layer.pick]

private def recover {V : Finset Point} (C : Tie.Coding V) (x : Point) : Point :=
  if h : ∃ a ∈ Tie.pool V, C.send a = x then h.choose.pt else (0,0)

private theorem recover_send {V : Finset Point} (C : Tie.Coding V)
    (a : Tie.Mark) (ha : a.pt ∈ V) : recover C (C.send a) = a.pt := by
  have h : ∃ b ∈ Tie.pool V, C.send b = C.send a := ⟨a,Tie.mem_pool.mpr ha,rfl⟩
  rw [recover,dite_eq_left h,C.injective h.choose_spec.1 (Tie.mem_pool.mpr ha) h.choose_spec.2]

private theorem strip {U : Finset Point} {f : Rim.Frame} (hs : f.Suitable U)
    (I : Inputs) (sub : I.points ⊆ U) :
    ((f.pad I).visible.filter fun p => decide (p ∈ U)) = I.visible := by
  have a := hs.a.fresh
  have b := hs.b.fresh
  have c := hs.c.fresh
  have na : f.inner.left ∉ U := fun m => (a.absent m).1 rfl
  have ra : f.inner.right ∉ U := fun m => (a.absent m).2 rfl
  have nb : f.gate.left ∉ U := fun m => (b.absent (f.inner.ext _ m)).1 rfl
  have rb : f.gate.right ∉ U := fun m => (b.absent (f.inner.ext _ m)).2 rfl
  have nc : f.outer.left ∉ U := fun m => (c.absent (f.gate.ext _ (f.inner.ext _ m))).1 rfl
  have rc : f.outer.right ∉ U := fun m => (c.absent (f.gate.ext _ (f.inner.ext _ m))).2 rfl
  rw [hs.visible sub]
  simp [Rim.Frame.visible,Rim.Ends.wrap,List.filter_append,na,ra,nb,rb,nc,rc]
  exact fun _ _ m => sub (Tie.visible_point m)

private theorem raw {U : Finset Point} {t : Params} (hs : (Tie.guards t.1).Suitable U)
    (C : Tie.Coding ((Tie.guards t.1).full U)) (hc : C.send = Tie.image t.2)
    (x : TaggedPoint) (hx : x ∈ activePool U) :
    let q := recover C (x.eval t)
    (q ∈ U ↔ x.tag.isFinite = true) ∧ (x.tag.isFinite = true → q = x.pt) := by
  let f := Tie.guards t.1
  have ext (p : Point) (m : p ∈ U) : p ∈ f.full U :=
    f.hidden.ext _ (f.outer.ext _ (f.gate.ext _ (f.inner.ext _ m)))
  have get (a : Tie.Mark) (ha : a.pt ∈ f.full U) :
      recover C (Tie.image t.2 a) = a.pt := hc ▸ recover_send C a ha
  simp only [activePool,Finset.mem_union,Finset.mem_image] at hx
  rcases hx with ((⟨p,m,rfl⟩ | ⟨p,m,rfl⟩) | ⟨p,m,rfl⟩) | ⟨k,_,rfl⟩
  · simp [TaggedPoint.eval,get ⟨p,.high⟩ (ext _ m),m,Tag.isFinite]
  · simp [TaggedPoint.eval,get ⟨p,.right⟩ (ext _ m),m,Tag.isFinite]
  · simp [TaggedPoint.eval,get ⟨p,.low⟩ (ext _ m),m,Tag.isFinite]
  · have ends (b : Tie.Boundary) : b.pick f ∈ f.full U ∧ b.pick f ∉ U := by
      rcases b with ⟨l,e⟩
      have a := hs.a.fresh
      have g := hs.b.fresh
      have o := hs.c.fresh
      have h := hs.d.inner.fresh
      cases l <;> cases e <;> constructor
      all_goals first
        | simp [Tie.Boundary.pick,Tie.Layer.pick,Rim.Frame.full,Rim.Frame.outside,
            Rim.Frame.middle,Rim.Frame.first]
          done
        | intro m
          first
            | exact (a.absent m).1 rfl
            | exact (a.absent m).2 rfl
            | exact (g.absent (f.inner.ext _ m)).1 rfl
            | exact (g.absent (f.inner.ext _ m)).2 rfl
            | exact (o.absent (f.gate.ext _ (f.inner.ext _ m))).1 rfl
            | exact (o.absent (f.gate.ext _ (f.inner.ext _ m))).2 rfl
            | exact (h.absent (f.gate.ext _ (f.inner.ext _ m))).1 rfl
            | exact (h.absent (f.gate.ext _ (f.inner.ext _ m))).2 rfl
    obtain ⟨m,n⟩ := ends (boundaryOfIdx k)
    simp only [TaggedPoint.eval,Tag.isFinite,Bool.false_eq_true,iff_false,false_implies, and_true]
    rw [get ⟨(boundaryOfIdx k).pick f,boundaryLevel (boundaryOfIdx k)⟩ m]
    exact n

private def projectList (U : Finset Point) (f : Point → Point) (xs : List Point) :=
  (xs.map f).filter fun p => decide (p ∈ U)

private theorem project_eval {U : Finset Point} {t : Params} (hs : (Tie.guards t.1).Suitable U)
    (C : Tie.Coding ((Tie.guards t.1).full U)) (hc : C.send = Tie.image t.2)
    {xs : List TaggedPoint} (inside : ∀ x ∈ xs, x ∈ activePool U) :
    decode xs = projectList U (recover C) (xs.map (TaggedPoint.eval t)) := by
    unfold projectList
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨mem,same⟩ := raw hs C hc x (inside _ List.mem_cons_self)
      have tail := ih (fun y hy => inside y (.tail _ hy))
      unfold decode SymbolicBridge.visibleReportSym at *
      by_cases h : x.tag.isFinite = true
      · simp [SymbolicBridge.reportable,h,same h,tail,show x.pt ∈ U by
          rw [← same h]; exact mem.mpr h]
      · simp [SymbolicBridge.reportable,h,mt mem.mp h,tail]

private theorem project_visible {U : Finset Point} {t : Params} (hs : (Tie.guards t.1).Suitable U)
    (C : Tie.Coding ((Tie.guards t.1).full U)) {I : Inputs} (sub : I.points ⊆ U)
    (H : Finset Point) :
    projectList U (recover C) (C.paint H ((Tie.guards t.1).pad I)).visible = I.visible := by
  let f := Tie.guards t.1
  have back : (C.paint H (f.pad I)).visible.map (recover C) = (f.pad I).visible := by
    rw [C.visible (Tie.confined _ sub) (Tie.guarded hs sub),List.map_map]
    conv => rhs; rw [← List.map_id (f.pad I).visible]
    exact List.map_congr_left fun p hp => recover_send C (Tie.key (f.pad I) H p)
      (Tie.confined _ sub (Tie.visible_point hp))
  rw [projectList,back,strip hs I sub]

/-- Any ordered hull certificate over the finite comparison pool decodes exactly.
The statement also permits demoted occurrences during an edit. -/
theorem exact_at {U : Finset Point} {t : Params} (hs : (Tie.guards t.1).Suitable U)
    (C : Tie.Coding ((Tie.guards t.1).full U)) (hc : C.send = Tie.image t.2)
    {I : Inputs} (sub : I.points ⊆ U) (H : Finset Point)
    {xs : List TaggedPoint} (inside : ∀ x ∈ xs, x ∈ activePool U)
    (hull : xs.map (TaggedPoint.eval t) =
      (C.paint H ((Tie.guards t.1).pad I)).visible) : decode xs = I.visible := by
  rw [project_eval hs C hc inside,hull,project_visible hs C sub]

private theorem project_diff (U : Finset Point) (f : Point → Point) (xs ys : List Point) :
    (projectList U f (ys.filter fun y => decide (y ∉ xs))).filter
      (fun y => decide (y ∉ projectList U f xs)) =
    (projectList U f ys).filter (fun y => decide (y ∉ projectList U f xs)) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases m : y ∈ xs
    · by_cases n : f y ∈ U
      · have old : f y ∈ projectList U f xs :=
          List.mem_filter.mpr ⟨List.mem_map_of_mem m,decide_eq_true n⟩
        simp [projectList] at old
        simp [projectList,m,n,old] at ih ⊢
        exact ih
      simp [projectList,m,n] at ih ⊢
      exact ih
    by_cases n : f y ∈ U <;> simp [projectList,m,n,List.filter_cons] at ih ⊢ <;> rw [ih]

/-- Decode a returned packet directly. A changed winning tag for an old
visible coordinate is internal to the merger and produces no output. -/
theorem report_at {U : Finset Point} {t : Params} (hs : (Tie.guards t.1).Suitable U)
    (C : Tie.Coding ((Tie.guards t.1).full U)) (hc : C.send = Tie.image t.2)
    {I J : Inputs} (one : I.points ⊆ U) (two : J.points ⊆ U) (H K : Finset Point)
    {xs : List TaggedPoint} (inside : ∀ x ∈ xs, x ∈ activePool U)
    (returned : xs.map (TaggedPoint.eval t) =
      (C.paint H ((Tie.guards t.1).pad I)).report (C.paint K ((Tie.guards t.1).pad J))) :
    (decode xs).filter (fun p => decide (p ∉ I.visible)) = I.report J := by
  rw [project_eval hs C hc inside,returned,Inputs.report,Inputs.report,
    ← project_visible hs C one H,project_diff,project_visible hs C two]

def Certificate (U : Finset Point) (I : Inputs) (xs : List TaggedPoint) : Prop :=
  (∀ p ∈ xs, p ∈ activePool U) ∧
    ∀ᶠ t in levels, xs.map (TaggedPoint.eval t) = (evaluated t I).visible

theorem visible {U : Finset Point} {I : Inputs} {xs : List TaggedPoint}
    (sub : I.points ⊆ U) (cert : Certificate U I xs) : decode xs = I.visible := by
  obtain ⟨t,⟨hs,C,hc⟩,h⟩ := ((supported U).and cert.2).exists
  rw [paint t I C hc] at h
  exact exact_at hs C hc sub ∅ cert.1 h

theorem report {U : Finset Point} {I J : Inputs} {xs ys : List TaggedPoint}
    (a : I.points ⊆ U) (b : J.points ⊆ U)
    (old : Certificate U I xs) (new : Certificate U J ys) :
    delta xs ys = I.report J := by
  rw [delta,visible a old,visible b new]
  rfl

end DCH.Unified.Merger.CertRefine.PerturbBridge
