module

public import DCH.Merger.Equality
public import DCH.Merger.Selection
import Mathlib.Tactic

/-! # Monotone search for the exits of an ordered family of rays

The search retains the last successful boundary piece. On a miss it advances
the boundary cursor, and on a hit it advances the ray cursor. Right and left
exits run in separate passes because each sequence is monotone.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set
open scoped Classical

inductive Piece where
  | edge (e : Edge)
  | down (a : Point)

def Piece.On (f : Piece) (p : Point) : Prop := match f with
  | .edge e => e.On p
  | .down a => Ray a p

structure Probe where
  origin : Point
  slope : Option ℝ
  right : Bool

def Probe.atTime (r : Probe) (t : ℝ) : Point := match r.slope with
  | none => (r.origin.1,r.origin.2+t)
  | some m =>
    if r.right then (r.origin.1+t,r.origin.2+t*m)
    else (r.origin.1-t,r.origin.2-t*m)

def Probe.On (r : Probe) (p : Point) : Prop := ∃ t ≥ 0, r.atTime t = p

def Probe.lineY (r : Probe) (m x : ℝ) := r.origin.2 + m*(x-r.origin.1)

def Probe.accept (r : Probe) (p : Point) : Prop := match r.slope with
  | none => p.1 = r.origin.1 ∧ r.origin.2 ≤ p.2
  | some m => p.2 = r.lineY m p.1 ∧ (if r.right then r.origin.1 ≤ p.1 else p.1 ≤ r.origin.1)

instance (r : Probe) (p : Point) : Decidable (r.accept p) := by
  unfold Probe.accept
  split <;> infer_instance

theorem Probe.accept_iff (r : Probe) (p : Point) : r.accept p ↔ r.On p := by
  cases h : r.slope with
  | none =>
    simp [Probe.accept,Probe.On,Probe.atTime,h,Prod.ext_iff]
    constructor
    · rintro ⟨hx,hy⟩
      exact ⟨p.2-r.origin.2,sub_nonneg.mpr hy,hx.symm,by ring⟩
    · rintro ⟨t,ht,hx,hy⟩
      exact ⟨hx.symm,by linarith⟩
  | some m =>
    cases d : r.right <;> simp [Probe.accept,Probe.On,Probe.atTime,Probe.lineY,h,d,Prod.ext_iff]
    · constructor
      · rintro ⟨hy,hx⟩
        exact ⟨r.origin.1-p.1,sub_nonneg.mpr hx,by ring,by rw [hy]; ring⟩
      · rintro ⟨t,ht,he,hh⟩
        exact ⟨by rw [←hh,←he]; ring,by linarith⟩
    · constructor
      · rintro ⟨hy,hx⟩
        exact ⟨p.1-r.origin.1,sub_nonneg.mpr hx,by ring,by rw [hy]; ring⟩
      · rintro ⟨t,ht,he,hh⟩
        exact ⟨by rw [←hh,←he]; ring,by linarith⟩

/-- For a ray from the interior, the unique hit on a collinear closed
segment is one of its endpoints. Test both in the parallel case. -/
def hit (r : Probe) : Piece → Option Point
  | .down a =>
    let p := match r.slope with
      | none => a
      | some m => (a.1,r.lineY m a.1)
    if r.accept p ∧ Ray a p then some p else none
  | .edge e =>
    match r.slope with
    | none =>
      let p := (r.origin.1,edgeHeight e.l e.r r.origin.1)
      if r.accept p ∧ e.On p then some p else none
    | some m =>
      let n := edgeSlope e.l e.r
      if m = n then
        if r.accept e.l then some e.l else if r.accept e.r then some e.r else none
      else
        let x := (e.intercept - (r.origin.2-m*r.origin.1))/(m-n)
        let p := (x,r.lineY m x)
        if r.accept p ∧ e.On p then some p else none

def Piece.Valid : Piece → Prop
  | .edge e => e.Valid
  | .down _ => True

theorem hit_sound {r : Probe} {f : Piece} (valid : f.Valid) {p : Point} (h : hit r f = some p) :
    r.On p ∧ f.On p := by
  cases f with
  | down a =>
    cases hs : r.slope <;> simp only [hit,hs] at h
    all_goals
      split at h
      · rename_i hh
        obtain rfl := Option.some.inj h
        exact ⟨(r.accept_iff _).mp hh.1,hh.2⟩
      · contradiction
  | edge e =>
    have left : e.On e.l := by
      have le : e.l.1 ≤ e.r.1 := by rcases valid with lt|eq; exact lt.le; exact (congrArg Prod.fst eq).le
      simp [Edge.On,edgeHeight,le]
    have right := Edge.on_right valid
    simp only [hit] at h
    split at h
    · split at h
      · rename_i hh
        obtain rfl := Option.some.inj h
        exact ⟨(r.accept_iff _).mp hh.1,hh.2⟩
      · contradiction
    · split at h
      · split at h
        · rename_i hh
          obtain rfl := Option.some.inj h
          exact ⟨(r.accept_iff _).mp hh,left⟩
        · split at h
          · rename_i hh
            obtain rfl := Option.some.inj h
            exact ⟨(r.accept_iff _).mp hh,right⟩
          · contradiction
      · split at h
        · rename_i hh
          obtain rfl := Option.some.inj h
          exact ⟨(r.accept_iff _).mp hh.1,hh.2⟩
        · contradiction

theorem hit_complete {r : Probe} {f : Piece} {p : Point} (hr : r.On p) (hf : f.On p) :
    ∃ q, hit r f = some q := by
  have h := (r.accept_iff _).mpr hr
  cases f with
  | down a =>
    change Ray a p at hf
    cases slope : r.slope with
    | none =>
      simp only [Probe.accept,slope] at h
      have yes : r.accept a ∧ Ray a a := by
        simp only [Probe.accept,slope,Ray]
        exact ⟨⟨hf.1.symm.trans h.1,h.2.trans hf.2⟩,True.intro,le_rfl⟩
      simp [hit,slope,yes.1,yes.2]
    | some m =>
      simp only [Probe.accept,slope] at h
      have eq : (a.1,r.lineY m a.1) = p := Prod.ext hf.1.symm (hf.1 ▸ h.1.symm)
      simp only [hit,slope,eq,(r.accept_iff _).mpr hr,hf,and_self,↓reduceIte]
      exact ⟨p,rfl⟩
  | edge e =>
    change e.On p at hf
    cases slope : r.slope with
    | none =>
      simp only [Probe.accept,slope] at h
      have eq : (r.origin.1,edgeHeight e.l e.r r.origin.1) = p := Prod.ext h.1.symm (h.1 ▸ hf.2.symm)
      simp only [hit,slope,eq,(r.accept_iff _).mpr hr,hf,and_self,↓reduceIte]
      exact ⟨p,rfl⟩
    | some m =>
      simp only [Probe.accept,slope] at h
      let n := edgeSlope e.l e.r
      have affine (x : ℝ) : edgeHeight e.l e.r x = n*x+e.intercept := by
        dsimp [n,edgeHeight,Edge.intercept]; ring
      have onLine := h.1.trans (show r.lineY m p.1 = r.lineY m p.1 from rfl)
      have formula : r.lineY m p.1 = n*p.1+e.intercept := onLine.symm.trans (hf.2.trans (affine _))
      by_cases par : m = n
      · have both (q : Point) (onEdge : e.On q) : q.2 = r.lineY m q.1 := by
          rw [onEdge.2,affine,←par]
          unfold Probe.lineY at formula ⊢
          rw [←par] at formula
          linarith
        by_cases hleft : r.accept e.l
        · simp [hit,slope,show m=edgeSlope e.l e.r from par,hleft]
        by_cases good : e.l = e.r
        · have same : p = e.l := Edge.at_left hf (hf.1.2.trans_eq (congrArg Prod.fst good).symm |>.antisymm hf.1.1)
          exact (hleft (same ▸ (r.accept_iff _).mpr hr)).elim
        have hle : e.l.1 ≤ e.r.1 := hf.1.1.trans hf.1.2
        by_cases hwidth : e.l.1 < e.r.1
        · have left : e.On e.l := by simp [Edge.On,edgeHeight,hle]
          have right : e.On e.r := Edge.on_right (.inl hwidth)
          have hright : r.accept e.r := by
            simp only [Probe.accept,slope]
            refine ⟨both e.r right,?_⟩
            cases dir : r.right
            · simp [dir] at h
              have yl := both e.l left
              exact (hleft (by simp [Probe.accept,slope,dir,yl,hf.1.1.trans h.2])).elim
            · simp [dir] at h
              exact h.2.trans hf.1.2
          simp [hit,slope,show m=edgeSlope e.l e.r from par,hleft,hright]
        · have px := (hf.1.2.trans (le_of_not_gt hwidth)).antisymm hf.1.1
          exact (hleft ((Edge.at_left hf px) ▸ (r.accept_iff _).mpr hr)).elim
      · let x := (e.intercept-(r.origin.2-m*r.origin.1))/(m-n)
        have hx : p.1 = x := by
          apply (eq_div_iff (sub_ne_zero.mpr par)).mpr
          dsimp [Probe.lineY] at formula
          linarith
        have eq : (x,r.lineY m x) = p := Prod.ext hx.symm (hx ▸ h.1.symm)
        change ∃ q, _ = some q
        unfold hit
        rw [slope]
        simp only [show ¬m=edgeSlope e.l e.r from par,↓reduceIte]
        change ∃ q, (if r.accept (x,r.lineY m x) ∧ e.On (x,r.lineY m x) then some (x,r.lineY m x) else none) = some q
        rw [eq]
        simp [(r.accept_iff _).mpr hr,hf]

/-- Ordered correspondence between future ray exits and the remaining
pieces. Several successive exits can share a piece. -/
inductive Located : List Point → List Piece → Prop
  | done (F : List Piece) : Located [] F
  | skip {x X f F} : Located (x::X) F → Located (x::X) (f::F)
  | emit {x X f F} : f.On x → Located X (f::F) → Located (x::X) (f::F)

private theorem Located.addFront {X F} (h : Located X F) (f : Piece) : Located X (f::F) := by
  cases X with
  | nil => exact .done _
  | cons a A => exact .skip h

private theorem Located.tail {x X F} (h : Located (x::X) F) : Located X F := by
  generalize hx : x::X = xs at h
  induction h generalizing x X with
  | done => cases hx
  | skip h ih =>
    cases hx
    exact (ih rfl).addFront _
  | emit hp h ih =>
    cases hx
    exact h

private theorem Located.discard {x X f F} (h : Located (x::X) (f::F)) (miss : ¬ f.On x) :
    Located (x::X) F := by
  cases h with
  | skip h => exact h
  | emit hp _ => exact (miss hp).elim

def scan : List Probe → List Piece → Option (List Point) × ℕ
  | [], _ => (some [],0)
  | _::_, [] => (none,0)
  | r::R, f::F =>
    match hit r f with
    | some x =>
      let (out,n) := scan R (f::F)
      (out.map (x::·),n+1)
    | none =>
      let (out,n) := scan (r::R) F
      (out,n+1)
termination_by R F => R.length+F.length
decreasing_by all_goals simp

def Represents (F : List Piece) (r : Probe) (x : Point) : Prop :=
  r.On x ∧ ∀ p, r.On p → (∃ f ∈ F, f.On p) → p = x

theorem scan_correct (R : List Probe) (F : List Piece) (X : List Point)
    (ordered : Located X F) (valid : ∀ f ∈ F, f.Valid)
    (rays : List.Forall₂ (Represents F) R X) :
    (scan R F).1 = some X ∧ (scan R F).2 ≤ R.length+F.length := by
  cases R with
  | nil => cases rays; simp [scan]
  | cons r R =>
    cases rays with
    | cons h hr =>
      rename_i x X
      cases F with
      | nil => cases ordered
      | cons f F =>
        cases hh : hit r f with
        | some p =>
          obtain ⟨h₁,h₂⟩ := hit_sound (valid f (by simp)) hh
          obtain rfl := h.2 p h₁ ⟨f,by simp,h₂⟩
          obtain ⟨hval,ht⟩ := scan_correct R (f::F) X ordered.tail valid hr
          simp only [scan,hh,hval,Option.map_some,List.length_cons,true_and]
          simp only [List.length_cons] at ht
          omega
        | none =>
          have absent : ¬ f.On x := by
            intro yes
            obtain ⟨p,hp⟩ := hit_complete h.1 yes
            simp [hh] at hp
          have weaken {r' : Probe} {x' : Point} (rep : Represents (f::F) r' x') : Represents F r' x' :=
            ⟨rep.1,fun p hp ⟨g,hg,hm⟩ => rep.2 p hp ⟨g,List.mem_cons_of_mem _ hg,hm⟩⟩
          obtain ⟨hval,ht⟩ := scan_correct (r::R) F (x::X) (ordered.discard absent)
            (fun g hg => valid g (List.mem_cons_of_mem _ hg)) (.cons (weaken h) (hr.imp (fun _ _ h => weaken h)))
          simp only [scan,hh,hval,List.length_cons,true_and]
          simp only [List.length_cons] at ht
          omega
termination_by R.length+F.length
decreasing_by all_goals subst_vars; simp

/-- If the hit coordinates increase weakly and only the common endpoint
can occupy a column on two successive pieces, the correspondence needed
by the scan follows from coverage. -/
def precedes (f g : Piece) : Prop :=
  ∀ p q, f.On p → g.On q → q.1 ≤ p.1 → p = q

theorem located_of_sorted (X : List Point) (F : List Piece)
    (ox : X.Pairwise (fun x y => x.1 ≤ y.1)) (of' : F.Pairwise precedes)
    (cover : ∀ x ∈ X, ∃ f ∈ F, f.On x) : Located X F := by
  cases X with
  | nil => exact .done F
  | cons x X =>
    cases F with
    | nil => simpa using cover x (by simp)
    | cons f F =>
      by_cases first : f.On x
      · exact .emit first (located_of_sorted X (f::F) (List.pairwise_cons.mp ox).2 of'
          (fun y hy => cover y (List.mem_cons_of_mem _ hy)))
      · obtain ⟨g,hg,hx⟩ := cover x (by simp)
        have hgF := (List.mem_cons.mp hg).resolve_left (fun eq => first (eq ▸ hx))
        apply Located.skip (located_of_sorted (x::X) F ox (List.pairwise_cons.mp of').2 ?_)
        intro y hy
        obtain ⟨u,hu,hy'⟩ := cover y hy
        rcases List.mem_cons.mp hu with rfl | h
        · have hxy : x.1 ≤ y.1 := by
            rcases List.mem_cons.mp hy with rfl|hy
            · rfl
            · exact (List.pairwise_cons.mp ox).1 y hy
          have eq := (List.pairwise_cons.mp of').1 g hgF y x hy' hx hxy
          exact ⟨g,hgF,eq ▸ hx⟩
        · exact ⟨u,h,hy'⟩
termination_by X.length+F.length
decreasing_by all_goals subst_vars; simp

/-- A finite roof's common endpoint has one ordinate, even with the final
singleton piece used to represent a one-vertex chain uniformly. -/
theorem edge_pieces_ordered {A : List Point} (h : A.Pairwise (fun p q => p.1 < q.1)) :
    ((edges A).map Piece.edge).Pairwise precedes := by
  rw [List.pairwise_map]
  obtain ⟨valid,order⟩ := edges_ordered h
  apply order.imp_of_mem
  intro e f he hf ord x y ex fy hxy
  change e.On x at ex
  change f.On y at fy
  rcases ord with lt|same
  · exact ((fy.1.1.trans (hxy.trans ex.1.2)).not_gt lt).elim
  · have eql : y.1 = f.l.1 := (hxy.trans (ex.1.2.trans_eq (congrArg Prod.fst same))).antisymm fy.1.1
    have eqr : x.1 = e.r.1 := ex.1.2.antisymm (((congrArg Prod.fst same).trans eql.symm).le.trans hxy)
    have xx : x = e.r := Prod.ext eqr (by rw [ex.2,eqr,(Edge.on_right (valid _ he)).2.symm])
    exact xx.trans (same.trans (Edge.at_left fy eql).symm)

end DCH.Merger.Overlay
