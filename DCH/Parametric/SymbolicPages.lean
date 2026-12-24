module

public import DCH.Parametric.SymbolicKeys
import Mathlib.Tactic

/-! Symbolic address pages copy endpoint keys from their children.
Search reads stable exponents and rebuilding preserves the same finite
support, including all cached separators and path siblings. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.Support
open Perturb Cslib.Algorithms.Lean
open scoped Classical
variable {α : Type*} {S : Set Point} {P : α→Prop}

def all (f : α→Prop) (xs : List α) := ∀ x∈xs,f x
theorem all_cons {a : α} {xs : List α} (h : P a) (t : all P xs) : all P (a::xs) :=
  fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ h) (t _)

def item (S : Set Point) (P : α→Prop) (e : Item α) := P e.data ∧ leaf S e.lo ∧ leaf S e.hi

def page (S : Set Point) (P : α→Prop) : Page α→Prop
  | .tip e => item S P e
  | .fork lo hi a b l r => leaf S lo ∧ leaf S hi ∧ leaf S a ∧ leaf S b ∧ page S P l ∧ page S P r

def frame (S : Set Point) (P : α→Prop) : Page.Frame α→Prop | .left s | .right s => page S P s
def focus (S : Set Point) (P : α→Prop) (v : Page.Focus α) := item S P v.entry ∧ all (frame S P) v.path
def growth (P : α→Prop) : BTree.Growth α→Prop | .one x => P x | .two a b => P a ∧ P b

theorem extremes {d : Page α} (h : page S P d) : leaf S d.low ∧ leaf S d.high := by
  cases d with
  | tip e => exact h.2
  | fork => exact ⟨h.1,h.2.1⟩

theorem link {l r : Page α} (a : page S P l) (b : page S P r) : page S P (Page.link l r) :=
  ⟨(extremes a).1,(extremes b).2,(extremes a).2,(extremes b).1,a,b⟩

theorem pairs (xs : List (Page α)) (h : all (page S P) xs) : all (page S P) (Page.pairs xs).ret := by
  induction xs using Page.pairs.induct with
  | case1 => exact h
  | case2 => exact h
  | case3 a b xs ih =>
    apply all_cons (link (h _ List.mem_cons_self) (h _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    exact ih (fun x mx => h x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mx)))

theorem collapse (d : Page α) (ok : page S P d) (xs : List (Page α)) (h : all (page S P) xs) :
    page S P (Page.collapse d xs).ret := by
  induction xs using Page.collapse.induct d with
  | case1 => simpa only [Page.collapse] using ok
  | case2 a => simpa only [Page.collapse] using h a List.mem_cons_self
  | case3 a b xs pass ih => simp only [Page.collapse];exact ih (pairs _ h)

theorem build (e : Item α) (ok : item S P e) (xs : List (Item α)) (h : all (item S P) xs) :
    page S P (Page.build e xs).ret := by
  apply collapse (.tip e) ok
  intro d m;obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m;exact h _ ma

theorem close (fs : List (Page.Frame α)) (ok : all (frame S P) fs) (v : Page α) (yes : page S P v) :
    page S P (Page.close fs v).ret := by
  induction fs generalizing v with
  | nil => exact yes
  | cons f fs ih =>
    apply ih (fun a ma => ok a (List.mem_cons_of_mem _ ma))
    have h := ok f List.mem_cons_self
    cases f with
    | left r => exact link yes h
    | right l => exact link h yes

theorem collect (d : Page α) (h : page S P d) (xs : List (Item α)) (ok : all (item S P) xs) :
    all (item S P) (Page.collect d xs).ret := by
  induction d generalizing xs with
  | tip e => exact all_cons h ok
  | fork lo hi a b l r il ir => exact il h.2.2.2.2.1 _ (ir h.2.2.2.2.2 xs ok)

theorem seek {old new_ : Point→ℕ} (same : ∀ p∈S,old p=new_ p) (x : Coord) (okX : coord S x)
    (d : Page α) (ok : page S P d) (fs : List (Page.Frame α)) (path : all (frame S P) fs) :
    Page.seek old x d fs=Page.seek new_ x d fs ∧ focus S P (Page.seek old x d fs).ret.1 := by
  induction d generalizing fs with
  | tip e => exact ⟨rfl,ok,path⟩
  | fork lo hi a b l r il ir =>
    obtain ⟨_,_,ha,hb,hl,hr⟩ := ok
    have eq := compare_eq same okX (b:=.separator a.atom b.atom) ⟨leaf_atom ha,leaf_atom hb⟩
    have left := il hl (.left r::fs) (all_cons hr path)
    have right := ir hr (.right l::fs) (all_cons hl path)
    by_cases branch : (compare old x (.separator a.atom b.atom)).ret=.lt
    · simp only [Page.seek,←eq,branch,ite_true];exact ⟨by rw [left.1],left.2⟩
    · simp only [Page.seek,←eq,branch,ite_false];exact ⟨by rw [right.1],right.2⟩

theorem repair (g : ℕ) (d : Store α) (c : Page.Focus α) (hc : focus S P c) (z : BTree.Growth (Item α)) (hz : growth (item S P) z) :
    growth (fun a => page S P a.dir) (Store.repair g d c z).ret := by
  cases z with
  | one a => exact close _ hc.2 _ hz
  | two a b =>
    let pg := Page.close c.path (Page.link (.tip a) (.tip b))
    let xs := (Page.collect pg.ret []).ret
    have good : all (item S P) xs := collect _ (close _ hc.2 _ (link (l:=.tip a) (r:=.tip b) hz.1 hz.2)) _ (by intro _ m;contradiction)
    unfold Store.repair;dsimp only;split
    · exact build a hz.1 xs good
    · exact ⟨build a hz.1 _ (fun x m => good x (List.mem_of_mem_take m)),build b hz.2 _ (fun x m => good x (List.mem_of_mem_drop m))⟩

end DCH.IntervalTree.Sentinels.Symbolic.Support
