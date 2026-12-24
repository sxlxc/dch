module

public import DCH.Perturb.Endpoints
public import DCH.Perturb.Online
public import DCH.Columns.Dictionary
import Mathlib.Tactic

/-! A common proof coupling of the raw and specialized point registries.
On each column a finite maximum of strictly increasing piecewise affine
functions interpolates every inverse perturbation in the finite prefix.
It gives a global order embedding, so ordinary red-black rotations and
survivor enumeration can use exactly the same comparison trace. -/

@[expose] public section
noncomputable section
namespace DCH.Perturb
open Filter
open scoped Topology Classical

namespace LexTransport

def cone (a b x : ℝ) := b+min ((x-a)/2) (2*(x-a))

theorem cone_strict (a b : ℝ) : StrictMono (cone a b) := by
  intro x y xy
  unfold cone; apply add_lt_add_right
  rcases le_total ((y-a)/2) (2*(y-a)) with h|h
  · rw [min_eq_left h]; exact (min_le_left ..).trans_lt (by linarith)
  · rw [min_eq_right h]; exact (min_le_right ..).trans_lt (by linarith)

def interpolate (move : Point→Point) (col x : ℝ) : List Point → ℝ
  | [] => x-1
  | p::ps => if p.1=col then max (cone (move p).2 p.2 x) (interpolate move col x ps)
      else interpolate move col x ps

theorem interpolate_strict (move : Point→Point) (col : ℝ) (xs : List Point) :
    StrictMono (fun y => interpolate move col y xs) := by
  induction xs with
  | nil => intro x y h; change x-1<y-1; linarith
  | cons p xs ih =>
    intro x y xy; simp only [interpolate]; split
    · exact max_lt_max (cone_strict _ _ xy) (ih xy)
    · exact ih xy

theorem interpolate_le (move : Point→Point) (col x y : ℝ) (xs : List Point) (base : x-1≤y)
    (cap : ∀ p ∈ xs, p.1=col → cone (move p).2 p.2 x ≤ y) : interpolate move col x xs≤y := by
  induction xs with
  | nil => exact base
  | cons p xs ih =>
    have tail := ih (fun q hq => cap q (List.mem_cons_of_mem _ hq))
    simp only [interpolate]; split
    · rename_i h; exact max_le (cap p List.mem_cons_self h) tail
    · exact tail

theorem cone_le_interpolate (move : Point→Point) (p : Point) (xs : List Point) (hp : p ∈ xs) (x : ℝ) :
    cone (move p).2 p.2 x ≤ interpolate move p.1 x xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp hp with rfl|m
    · simp only [interpolate,ite_true]; exact le_max_left ..
    · simp only [interpolate]; split
      · exact (ih m).trans (le_max_right ..)
      · exact ih m

def embedding (move : Point→Point) (xs : List Point) : Columns.Dictionary.Key ↪o Columns.Dictionary.Key :=
  OrderEmbedding.ofStrictMono (fun k => toLex ((ofLex k).1,interpolate move (ofLex k).1 (ofLex k).2 xs)) (by
    intro a b ab
    rw [Prod.Lex.toLex_lt_toLex]
    have lt : toLex (ofLex a) < toLex (ofLex b) := ab
    rcases Prod.Lex.toLex_lt_toLex.mp lt with left|⟨eq,right⟩
    · exact Or.inl left
    · exact Or.inr ⟨eq,by rw [eq]; exact interpolate_strict _ _ _ right⟩)

private theorem cone_eventual (tag : Point→ℕ) (p q : Point) (eq : p.1=q.1) :
    ∀ᶠ η in PositiveLimit, cone (lift (serialError tag) η q).2 q.2 (lift (serialError tag) η p).2 ≤ p.2 := by
  rcases lt_trichotomy p.2 q.2 with lt|same|gt
  · have h := (lift_height_tendsto (serialError_tendsto tag p)).sub (lift_height_tendsto (serialError_tendsto tag q))
    have bound := (h.const_mul 2).eventually_lt (tendsto_const_nhds (x:=p.2-q.2)) (by linarith)
    filter_upwards [bound] with η below
    unfold cone; have := min_le_right (((lift (serialError tag) η p).2-(lift (serialError tag) η q).2)/2)
      (2*((lift (serialError tag) η p).2-(lift (serialError tag) η q).2))
    change 2*((lift (serialError tag) η p).2-(lift (serialError tag) η q).2)<p.2-q.2 at below
    linarith
  · have e : p=q := Prod.ext eq same; subst q
    exact Eventually.of_forall fun _ => by simp [cone]
  · have h := (lift_height_tendsto (serialError_tendsto tag p)).sub (lift_height_tendsto (serialError_tendsto tag q))
    have bound := (h.div_const 2).eventually_lt (tendsto_const_nhds (x:=p.2-q.2)) (by linarith)
    filter_upwards [bound] with η below
    unfold cone; have := min_le_left (((lift (serialError tag) η p).2-(lift (serialError tag) η q).2)/2)
      (2*((lift (serialError tag) η p).2-(lift (serialError tag) η q).2))
    change ((lift (serialError tag) η p).2-(lift (serialError tag) η q).2)/2<p.2-q.2 at below
    linarith

theorem eventual (S : Finset Point) (tag : Point→ℕ) :
    ∀ᶠ η in PositiveLimit, ∀ p ∈ S, let v := lift (serialError tag) η
      embedding v S.toList (toLex (v p)) = toLex p := by
  have coneBound : ∀ᶠ η in PositiveLimit, ∀ p ∈ S, ∀ q ∈ S, q.1=p.1 →
      cone (lift (serialError tag) η q).2 q.2 (lift (serialError tag) η p).2 ≤ p.2 := by
    refine (eventually_all_finset _).mpr fun p _ => (eventually_all_finset _).mpr fun q _ => ?_
    by_cases h : q.1=p.1
    · exact (cone_eventual tag p q h.symm).mono fun _ v _ => v
    · exact Eventually.of_forall fun _ e => (h e).elim
  have baseBound : ∀ᶠ η in PositiveLimit, ∀ p ∈ S, (lift (serialError tag) η p).2-1≤p.2 := by
    refine (eventually_all_finset _).mpr fun p _ => ?_
    have h := (lift_height_tendsto (serialError_tendsto tag p)).eventually_lt (tendsto_const_nhds (x:=p.2+1)) (by linarith)
    exact h.mono fun _ v => by change _ < p.2+1 at v; linarith
  filter_upwards [coneBound,baseBound] with η bound base p hp
  let v := lift (serialError tag) η
  change toLex (p.1,interpolate v p.1 (v p).2 S.toList)=toLex p
  have high := interpolate_le v p.1 (v p).2 p.2 S.toList (base p hp)
    (fun q hq eq => bound p hp q (Finset.mem_toList.mp hq) eq)
  have low := cone_le_interpolate v p S.toList (Finset.mem_toList.mpr hp) (v p).2
  simp only [cone,sub_self,zero_div,mul_zero,min_self,add_zero] at low
  rw [le_antisymm high low]

end LexTransport
end DCH.Perturb
