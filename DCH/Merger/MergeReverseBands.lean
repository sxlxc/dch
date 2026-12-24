module

public import DCH.Merger.InitialCertificate
import Mathlib.Tactic

/-! Phase-I site boundaries are implementation details. Fuse reversed
fragments that meet at a former site cut, leaving actual equality handles at
the boundaries of each complete newly reversed streak. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.SiteBand
open Set Overlay

variable {S T U : Finset Point} {H : Finset Shortcut}
local notation "B" => SiteBand S T H

def normalize : B → B
  | .ordinary (.inverted e f) => .reversed (.equality e) (.equality f)
  | b => b

def leftCut : B → Bool | .reversed (.cut _) _ => true | _ => false

def rightCut : B → Bool | .reversed _ (.cut _) => true | _ => false

def put (b : B) (tail : List B) : List B := match b,tail with
  | .reversed a (.cut _), .reversed (.cut _) d :: rest => .reversed a d :: rest
  | _,_ => b :: tail

def fuse (input : List B) : List B := input.foldr (fun b => put b.normalize) []

theorem normalize_ok (b : B) (sound : b.Sound U) :
    b.normalize.Sound U ∧ b.normalize.lo=b.lo ∧ b.normalize.hi=b.hi ∧
    (∀ e f, b.normalize ≠ .ordinary (.inverted e f)) := by
  cases b with
  | ordinary b =>
    cases b with
    | normal => exact ⟨sound,rfl,rfl,by simp [normalize]⟩
    | inverted => exact ⟨⟨trivial,trivial,sound⟩,rfl,rfl,by simp [normalize]⟩
  | reversed => exact ⟨sound,rfl,rfl,by simp [normalize]⟩

theorem Tiling.restrictions {l r : ℝ} {F : List B} (cert : Tiling U l r F) :
    ∀ b ∈ F, b.Sound U ∧ l ≤ b.lo ∧ b.lo < b.hi ∧ b.hi ≤ r := by
  induction cert with
  | nil => simp
  | cons b sound width rest ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨sound,le_rfl,width,rest.span⟩
    · obtain ⟨s,ll,lr,rr⟩ := ih _ hc
      exact ⟨s,width.le.trans ll,lr,rr⟩

theorem cut_sign {l r : ℝ} (model : RoofSite S T U H l r) (b : B) (hb : b.Sound U)
    (left : b.lo ∈ Icc l r) (right : b.hi ∈ Icc l r) (w : b.lo ≤ b.hi) :
    (b.leftCut = true ↔ roof (UpperChain U) b.lo < roof (UpperChain S) b.lo) ∧
    (b.rightCut = true ↔ roof (UpperChain U) b.hi < roof (UpperChain S) b.hi) := by
  have eq (e : EdgeEquality S T H) (inSite : e.point.1 ∈ Icc l r) :
      ¬ roof (UpperChain U) e.point.1 < roof (UpperChain S) e.point.1 :=
    (model.frontier_height e.facing inSite).symm.trans e.height |>.ge.not_gt
  cases b with
  | ordinary b =>
    cases b with
    | normal a b =>
      exact ⟨iff_of_false (by change ¬false=true; decide) (hb.2 _ ⟨le_rfl,w⟩).not_gt,iff_of_false (by change ¬false=true; decide) (hb.2 _ ⟨w,le_rfl⟩).not_gt⟩
    | inverted a b => exact ⟨iff_of_false (by change ¬false=true; decide) (eq a left),iff_of_false (by change ¬false=true; decide) (eq b right)⟩
  | reversed a b =>
    cases a <;> cases b <;> first
      | exact ⟨iff_of_false (by change ¬false=true; decide) (eq _ left),iff_of_false (by change ¬false=true; decide) (eq _ right)⟩
      | exact ⟨iff_of_false (by change ¬false=true; decide) (eq _ left),iff_of_true rfl hb.2.1⟩
      | exact ⟨iff_of_true rfl hb.1,iff_of_false (by change ¬false=true; decide) (eq _ right)⟩
      | exact ⟨iff_of_true rfl hb.1,iff_of_true rfl hb.2.1⟩

structure Fused (U : Finset Point) (l r : ℝ) (F : List B) : Prop where
  tiling : Tiling U l r F
  ends : ∀ b ∈ F, (b.leftCut = true → b.lo = l) ∧ (b.rightCut = true → b.hi = r)
  ordinary : ∀ b ∈ F, ∀ e f, b ≠ .ordinary (.inverted e f)

private theorem put_plain (b c : B) (F : List B) (endpt : b.rightCut = false) : put b (c::F) = b::c::F := by
  cases b with
  | ordinary => rfl
  | reversed a b => cases b <;> simp_all [put,rightCut]

private theorem put_pair {b c : B} (right : b.rightCut = true) (left : c.leftCut = true)
    (F : List B) (equal : b.hi=c.lo) (first : b.Sound U) (second : c.Sound U)
    :
    ∃ a, put b (c::F) = a::F ∧ a.lo=b.lo ∧ a.hi=c.hi ∧ a.Sound U ∧
      a.leftCut=b.leftCut ∧ a.rightCut=c.rightCut ∧ ∀ e f, a ≠ .ordinary (.inverted e f) := by
  cases b with
  | ordinary => simp [rightCut] at right
  | reversed a x =>
    cases x with
    | equality => simp [rightCut] at right
    | cut x =>
      cases c with
      | ordinary => simp [leftCut] at left
      | reversed y d =>
        cases y with
        | equality => simp [leftCut] at left
        | cut y =>
          change x=y at equal
          subst y
          refine ⟨.reversed a d,rfl,rfl,rfl,⟨first.1,second.2.1,?_⟩,by cases a <;> rfl,by cases d <;> rfl,by simp⟩
          intro z h
          rcases lt_trichotomy z x with h₁|rfl|h₂
          · exact first.2.2 _ ⟨h.1,h₁⟩
          · exact first.2.1
          · exact second.2.2 _ ⟨h₂,h.2⟩

private theorem nil_bounds {l r : ℝ} (h : Tiling (S := S) (T := T) (H := H) U l r []) : l=r := by cases h; rfl

private theorem dest_cons {l r : ℝ} {c : B} {F : List B} (h : Tiling U l r (c::F)) :
    l=c.lo ∧ c.Sound U ∧ c.lo<c.hi ∧ Tiling U c.hi r F := by
  cases h; exact ⟨rfl,by assumption,by assumption,by assumption⟩

private theorem prepend {p r : ℝ} (b : B) {F : List B} (first : b.Sound U) (w : b.lo < b.hi)
    (normal : ∀ e f, b ≠ .ordinary (.inverted e f)) (rest : Fused U p r F) (eq : b.hi=p)
    (model : RoofSite S T U H b.lo r) : Fused U b.lo r (put b F) := by
  subst p
  cases arr : F with
  | nil =>
    have eq : b.hi = r := nil_bounds (arr ▸ rest.tiling)
    have seq : put b [] = [b] := by cases b with | ordinary => rfl | reversed a d => cases d <;> rfl
    rw [seq,←eq]
    exact ⟨.cons b first w (.nil _),by simp,by simpa using normal⟩
  | cons c G =>
    subst F
    obtain ⟨tile,ends,ordinary⟩ := rest
    obtain ⟨joint,sound,cw,tail⟩ := dest_cons tile
    have before : b.hi < c.hi := joint ▸ cw
    have ab : b.lo < c.lo := joint ▸ w
    have lim := tail.span
    have bc := (cut_sign model b first ⟨le_rfl,w.le.trans (before.le.trans lim)⟩
      ⟨w.le,before.le.trans lim⟩ w.le).2
    have cc := (cut_sign model c sound ⟨ab.le,cw.le.trans lim⟩ ⟨ab.le.trans cw.le,lim⟩ cw.le).1
    have restCuts (t : B) (h : t ∈ G) : t.leftCut = false := by
      have before := (tail.restrictions _ h).2.1
      have ht := (ends _ (List.mem_cons_of_mem _ h)).1
      cases mark : t.leftCut with
      | false => rfl
      | true => exact (cw.not_ge (before.trans_eq ((ht mark).trans joint))).elim
    have aft (t : B) (h : t ∈ G) :
        (t.leftCut = true → t.lo=b.lo) ∧ (t.rightCut = true → t.hi=r) :=
      ⟨fun yes => (Bool.noConfusion (yes.symm.trans (restCuts t h))),(ends _ (List.mem_cons_of_mem _ h)).2⟩
    cases mark : b.rightCut with
    | false =>
      rw [put_plain _ _ _ mark]
      have noL : c.leftCut ≠ true := fun yes => Bool.noConfusion (mark.symm.trans (bc.mpr (joint ▸ cc.mp yes)))
      refine ⟨.cons b first w (joint.symm ▸ .cons c sound cw tail),?_,?_⟩
      · intro t h
        rcases List.mem_cons.mp h with rfl | rest
        · exact ⟨fun _ => rfl,fun yes => (Bool.noConfusion (mark.symm.trans yes))⟩
        rcases List.mem_cons.mp rest with rfl|other
        · exact ⟨fun yes => (noL yes).elim,(ends _ (by simp)).2⟩
        · exact aft _ other
      · intro t h; exact (List.mem_cons.mp h).elim (fun eq => eq ▸ normal) (ordinary t)
    | true =>
      obtain ⟨a,seq,al,ar,asound,ac,dc,an⟩ := put_pair mark (cc.mpr (joint ▸ bc.mp mark)) G joint first sound
      rw [seq]
      have piece : Tiling U a.lo r (a::G) := .cons a asound (al.symm ▸ ar.symm ▸ w.trans before) (ar.symm ▸ tail)
      refine ⟨al ▸ piece,?_,?_⟩
      · intro t h
        rcases List.mem_cons.mp h with rfl|ht
        · exact ⟨fun _ => al,fun yes => ar.trans ((ends c (by simp)).2 (dc ▸ yes))⟩
        · exact aft t ht
      · intro t h; exact (List.mem_cons.mp h).elim (fun eq => eq ▸ an) (fun ht => ordinary _ (List.mem_cons_of_mem _ ht))

theorem fuse_correct {l r : ℝ} {input : List B} (tile : Tiling U l r input) (model : RoofSite S T U H l r) :
    Fused U l r (fuse input) := by
  induction tile with
  | nil => exact ⟨.nil _,by simp [fuse],by simp [fuse]⟩
  | cons b sound width tail ih =>
    obtain ⟨ok,lo,hi,norm⟩ := normalize_ok b sound
    have child := ih (model.restrict width.le le_rfl)
    have fixed := prepend b.normalize ok (lo.symm ▸ hi.symm ▸ width) norm child hi (lo.symm ▸ model)
    exact lo ▸ fixed

end DCH.Merger.SiteBand
