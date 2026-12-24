module

public import DCH.IntervalTree.DirectoryEdit
public import DCH.IntervalTree.Cursor
import Mathlib.Tactic

/-! An endpoint insertion changes one child descriptor or replaces it
with two. The former operation only updates the saved comparisons.
The latter rebuilds one or two bounded-size directories. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree
open Cslib.Algorithms.Lean

inductive Growth (α : Type*)
  | one (a : α)
  | two (a b : α)
deriving Inhabited

namespace Growth
variable {α β : Type*}
def elems : Growth α → List α | .one a => [a] | .two a b => [a,b]
def map (f : α → β) : Growth α → Growth β | .one a => .one (f a) | .two a b => .two (f a) (f b)
def extra : Growth α → ℕ | .one _ => 0 | .two _ _ => 1
@[simp] theorem elems_map (f : α → β) (v : Growth α) : (v.map f).elems = v.elems.map f := by cases v <;> rfl
@[simp] theorem extra_map (f : α → β) (v : Growth α) : (v.map f).extra = v.extra := by cases v <;> rfl
@[simp] theorem length_elems (v : Growth α) : v.elems.length = v.extra+1 := by cases v <;> rfl
theorem extra_le (v : Growth α) : v.extra ≤ 1 := by cases v <;> simp [extra]
end Growth

namespace Directory
variable {α : Type*}

/-- The lists occur only in the mathematical description of a saved
cursor. The implementation stores and copies separator records. -/
theorem seek_position (x : ℝ) (p : Directory α) (fs : List (Frame α)) (xs : List (Child α)) :
    surrounding (seek x p fs).ret.path xs =
      surrounding fs ((p.page.position x).left ++ xs ++ (p.page.position x).right) := by
  induction p generalizing fs with
  | tip => simp [page,Page.position,seek]
  | fork lo hi cut l r il ir =>
    by_cases lt : x < cut
    · simp [page,Page.position,seek,lt,il,surrounding,Frame.surround,List.append_assoc]
    · simp [page,Page.position,seek,lt,ir,surrounding,Frame.surround,List.append_assoc]
end Directory

structure Store (α : Type*) where
  arity : ℕ
  dir : Directory α

namespace Store
open Directory
variable {α : Type*}

def entries (p : Store α) := p.dir.page.entries

structure Valid (p : Store α) (min g : ℕ) : Prop where
  count : p.entries.length = p.arity
  lower : min ≤ p.arity
  upper : p.arity ≤ 2*g
  shape : p.dir.page.height ≤ Nat.clog 2 (2*g)
  ordered : p.entries.Pairwise (fun a b => a.hi < b.lo)
  widths : ∀ a ∈ p.entries, a.lo ≤ a.hi
  fields : p.dir.WellFormed

def pack (fallback : Child α) (xs : List (Child α)) (count : ℕ) : TimeM ℕ (Store α) :=
  let b := build fallback xs
  ⟨⟨count,b.ret⟩,b.time+1⟩

theorem pack_spec (a : Child α) (xs : List (Child α)) (min g count : ℕ)
    (size : xs.length = count) (ne : 0 < count) (lb : min ≤ count) (ub : count ≤ 2*g)
    (ord : xs.Pairwise (fun a b => a.hi < b.lo)) (width : ∀ a ∈ xs, a.lo ≤ a.hi) :
    let out := pack a xs count
    out.ret.entries = xs ∧ out.ret.Valid min g ∧ out.time ≤ 13*count+2 := by
  have ⟨contents,wf,height,time⟩ := build_correct a xs (List.ne_nil_of_length_pos (size ▸ ne)) ord width
  have eq : (pack a xs count).ret.entries = xs := contents
  refine ⟨eq,⟨(congrArg List.length eq).trans size,lb,ub,height.trans (Nat.clog_mono_right _ (size ▸ ub)),
    by rw [eq]; exact ord,by rw [eq]; exact width,wf⟩,?_⟩
  dsimp [pack]; omega

/-- Replace the descriptor at a saved cursor and repair a parent overflow. -/
def repair (g : ℕ) (p : Store α) (whereAt : Focus α) : Growth (Child α) → TimeM ℕ (Growth (Store α))
  | .one a =>
    let q := close whereAt.path (.tip a)
    ⟨.one ⟨p.arity,q.ret⟩,q.time+2⟩
  | .two a b =>
    let q := close whereAt.path (link (.tip a) (.tip b))
    let xs := collect q.ret []
    if p.arity < 2*g then
      let b := pack a xs.ret (p.arity+1)
      ⟨.one b.ret,q.time+xs.time+b.time+9⟩
    else
      let l := pack a (xs.ret.take g) g
      let r := pack b (xs.ret.drop g) (p.arity+1-g)
      ⟨.two l.ret r.ret,q.time+xs.time+2*g+l.time+r.time+12⟩

def replacement (p : Store α) (x : ℝ) (us : Growth (Child α)) :=
  let pos := p.dir.page.position x
  pos.left ++ us.elems ++ pos.right

theorem replacement_length (p : Store α) (x : ℝ) (us : Growth (Child α)) :
    (p.replacement x us).length = p.entries.length+us.extra := by
  have eq := congrArg List.length (p.dir.page.position_eq x)
  simp only [List.length_append,List.length_cons] at eq
  simp only [replacement,List.length_append,Growth.length_elems,entries]
  omega

/-- For an ordinary parent the one-page result satisfies its original
minimum. Both pages created on overflow satisfy the non-root minimum,
including when it is the root that overflows. -/
theorem repair_spec {min g : ℕ} (hg : 2 ≤ g) (p : Store α) (vp : p.Valid min g) (x : ℝ)
    (us : Growth (Child α)) (ord : (p.replacement x us).Pairwise (fun a b => a.hi < b.lo))
    (width : ∀ a ∈ p.replacement x us, a.lo ≤ a.hi) :
    let z := seek x p.dir []
    let out := repair g p z.ret us
    out.ret.elems.flatMap entries = p.replacement x us ∧
    (match out.ret with | .one v => v.Valid min g | .two a b => a.Valid g g ∧ b.Valid g g) ∧
    out.time ≤ 5*p.dir.page.height+5+(34*g+36)*us.extra := by
  let z := (seek x p.dir []).ret
  have length := (seek_spec x p.dir []).2.2.2.1
  change z.path.length ≤ 0+p.dir.page.height at length
  have he := (seek_spec x p.dir []).2.2.1
  change rebuiltHeight z.path 0 = p.dir.page.height at he
  have path := seek_safe x p.dir vp.fields [] (by intro f hf; contradiction)
  have expected := seek_position x p.dir [] us.elems
  change surrounding z.path us.elems = p.replacement x us at expected
  have count := replacement_length p x us
  rw [vp.count] at count
  cases us with
  | one a =>
    have ⟨ents,height,time⟩ := close_spec z.path (.tip a)
    let t : Store α := ⟨p.arity,(close z.path (.tip a)).ret⟩
    have eq : t.entries = p.replacement x (.one a) := ents.trans expected
    have wf := close_wf z.path (.tip a) ⟨trivial,rfl,rfl⟩ path (expected ▸ ord) (expected ▸ width)
    refine ⟨(by simpa only [repair,Growth.elems,List.flatMap_cons,List.flatMap_nil,List.append_nil] using eq),
      ⟨eq ▸ count,vp.lower,vp.upper,height.le.trans (he ▸ vp.shape),eq ▸ ord,eq ▸ width,wf⟩,?_⟩
    change (close z.path (.tip a)).time+2 ≤ 5*p.dir.page.height+5+_*0
    omega
  | two a b =>
    let q := close z.path (link (.tip a) (.tip b))
    let xs := collect q.ret []
    have eq : xs.ret = p.replacement x (.two a b) := by
      simpa only [xs,List.append_nil] using (collect_spec q.ret []).1.trans
        (congrArg (· ++ []) ((close_spec z.path _).1.trans expected))
    have tc := (close_spec z.path (link (.tip a) (.tip b))).2.2
    have xc := (collect_spec q.ret []).2
    have size : xs.ret.length = p.arity+1 := eq ▸ count
    have en : q.ret.page.entries.length = p.arity+1 := by
      have eqx := (collect_spec q.ret []).1
      simp only [List.append_nil] at eqx
      rwa [←eqx]
    change q.time = _ at tc
    change xs.time+1 = _ at xc
    rw [en] at xc
    have order := eq ▸ ord
    have widths := eq ▸ width
    by_cases fit : p.arity < 2*g
    · simp only [repair,fit,ite_true,Growth.elems,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      obtain ⟨es,well,cost⟩ := pack_spec a xs.ret min g _ size (by omega) (by have := vp.lower; omega)
        (by omega) order widths
      exact ⟨es.trans eq,well,by change q.time+xs.time+(pack a xs.ret (p.arity+1)).time+9 ≤ _; exact
        (show q.time+xs.time+(pack a xs.ret (p.arity+1)).time+9 ≤ 5*p.dir.page.height+5+(34*g+36)*1 by omega)⟩
    · simp only [repair,fit,ite_false,Growth.elems,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      have full : p.arity = 2*g := by have := vp.upper; omega
      have lsz : (xs.ret.take g).length = g := by simp [size,full]; omega
      have rsz : (xs.ret.drop g).length = p.arity+1-g := by simp [size]
      have joined := List.take_append_drop g xs.ret
      have ordered := List.pairwise_append.mp (joined ▸ order)
      have ⟨ls,lw,lc⟩ := pack_spec a (xs.ret.take g) g g g lsz (by omega) le_rfl (by omega)
        ordered.1 (fun u h => widths u (List.mem_of_mem_take h))
      have ⟨rs,rw,rc⟩ := pack_spec b (xs.ret.drop g) g g _ rsz (by omega) (by omega) (by omega)
        ordered.2.1 (fun u h => widths u (List.mem_of_mem_drop h))
      refine ⟨(congrArg₂ List.append ls rs).trans (joined.trans eq),⟨lw,rw⟩,?_⟩
      change q.time+xs.time+2*g+(pack a (xs.ret.take g) g).time+(pack b (xs.ret.drop g) (p.arity+1-g)).time+12
        ≤ 5*p.dir.page.height+5+(34*g+36)*1
      omega
end Store
end DCH.IntervalTree.BTree
