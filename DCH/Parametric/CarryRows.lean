module

public import DCH.Parametric.RecordCatalog
import Mathlib.Tactic

/-! Recover the stable input references of a promoted primary chain from
the retired named chunks. Pairwise merging scans their ordered streams
in O(m log g) work over a rank of g blocks with m reported lines. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.RecordCatalog
open Kinetic IntervalTree Cslib.Algorithms.Lean Sentinels.Symbolic.RecordKeys
open scoped Classical

def rowLe (a b : Row) := decide (a.point.1≤b.point.1)
def Sorted (xs : List Row) := xs.Pairwise (fun a b => rowLe a b=true)

def merge (xs ys : List Row) : TimeM ℕ (List Row) :=
  ⟨xs.merge ys rowLe,4*(xs.length+ys.length)⟩

theorem merge_sorted {xs ys : List Row} (l : Sorted xs) (r : Sorted ys) : Sorted (merge xs ys).ret := by
  apply List.pairwise_merge _ _ _ _ l r
  · simp only [rowLe,decide_eq_true_eq];exact fun _ _ _ => le_trans
  · intro a b;simpa [rowLe] using le_total a.point.1 b.point.1

theorem pairs_rows (xss : List (List Row)) :
    ((pairs merge xss).ret.flatten).Perm xss.flatten ∧
      ((∀ xs∈xss,Sorted xs)→∀ ys∈(pairs merge xss).ret,Sorted ys) := by
  match xss with
  | [] | [_] => exact ⟨.refl _,id⟩
  | x::y::rest =>
    obtain ⟨old,ok⟩ := pairs_rows rest
    refine ⟨?_,?_⟩
    · change ((x.merge y rowLe)++(pairs merge rest).ret.flatten).Perm (x++(y++rest.flatten))
      simpa only [List.append_assoc] using ((List.merge_perm_append rowLe : (x.merge y rowLe).Perm (x++y)).append old)
    · intro h a m
      rcases List.mem_cons.mp m with rfl|m
      · exact merge_sorted (h _ List.mem_cons_self) (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact ok (fun k mk => h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mk))) a m

theorem rounds_rows (k : ℕ) (xss : List (List Row)) :
    ((joinRounds merge xss k).ret.flatten).Perm xss.flatten ∧
    ((∀ xs∈xss,Sorted xs)→∀ ys∈(joinRounds merge xss k).ret,Sorted ys) ∧
    (xss.length≤2^k→(joinRounds merge xss k).ret.length≤1) := by
  induction k generalizing xss with
  | zero => exact ⟨.refl _,id,id⟩
  | succ k ih =>
    obtain ⟨old,ok⟩ := pairs_rows xss
    obtain ⟨eq,sort,len⟩ := ih (pairs merge xss).ret
    exact ⟨eq.trans old,fun h => sort (ok h),fun cap => len (by rw [pairs_len];rw [pow_succ] at cap;omega)⟩

def combine (xss : List (List Row)) : TimeM ℕ (List Row) :=
  let z := joinRounds merge xss (Nat.clog 2 xss.length)
  ⟨z.ret.headD [],z.time+1⟩

theorem combine_ok (xss : List (List Row)) (sort : ∀ xs∈xss,Sorted xs) :
    (combine xss).ret.Perm xss.flatten ∧ Sorted (combine xss).ret ∧
    (combine xss).time≤1+Nat.clog 2 xss.length*(4*xss.flatten.length+xss.length) := by
  let k := Nat.clog 2 xss.length
  let z := joinRounds merge xss k
  obtain ⟨eq,ss,cap⟩ := rounds_rows k xss
  have len : z.ret.length≤1 := cap (Nat.le_pow_clog (by decide) _)
  obtain ⟨_,work⟩ := rounds_cost merge List.length (fun _ => 0) 4 (fun a b => List.length_merge ..) (fun a b => by simp [merge]) k xss
  have payment : z.time≤k*(4*xss.flatten.length+xss.length) := by simpa [z,massOf,List.length_flatten] using work
  refine ⟨?_,?_,Nat.add_comm .. ▸ Nat.add_le_add_right payment 1⟩
  · change (z.ret.headD []).Perm _
    change z.ret.flatten.Perm _ at eq
    cases e : z.ret with
    | nil => simpa [e] using eq
    | cons x xs =>
      have nil : xs=[] := by simp [e] at len;exact len
      simpa [e,nil] using eq
  · change Sorted (z.ret.headD [])
    cases e : z.ret with
    | nil => exact .nil
    | cons x xs => exact ss sort x (show x∈z.ret from e ▸ List.mem_cons_self)

def select : List Row→List Point→TimeM ℕ (List Row)
  | _,[] | [],_ => ⟨[],1⟩
  | r::rs,p::ps =>
    if r.point=p then let z := select rs ps; ⟨r::z.ret,z.time+4⟩
    else let z := select rs (p::ps); ⟨z.ret,z.time+4⟩

theorem select_work (rows : List Row) (ps : List Point) : (select rows ps).time≤4*rows.length+1 := by
  induction rows generalizing ps with
  | nil => cases ps <;> exact le_rfl
  | cons r rs ih =>
    cases ps with
    | nil => exact Nat.le_add_left ..
    | cons p ps =>
      simp only [select,List.length_cons];split
      · have h := ih ps;change (select rs ps).time+4≤_;omega
      · have h := ih (p::ps);change (select rs (p::ps)).time+4≤_;omega

theorem select_of (tag : Point→ℕ) (xs : List Row) (ys : List Point) (s : Sorted xs)
    (t : ys.Pairwise (fun a b => a.1<b.1)) (sub : ∀ p∈ys,Row.ofPoint tag p∈xs)
    (valid : ∀ r∈xs,r=Row.ofPoint tag r.point) : (select xs ys).ret=ys.map (Row.ofPoint tag) := by
  induction xs generalizing ys with
  | nil => cases ys with
           | nil => rfl
           | cons p ps => exact (List.not_mem_nil (sub _ List.mem_cons_self)).elim
  | cons r rs ih =>
    cases ys with
    | nil => rfl
    | cons p ps =>
      have order := List.pairwise_cons.mp t
      have xsord := List.pairwise_cons.mp s
      have right : ∀ a∈rs,a=Row.ofPoint tag a.point := fun a m => valid a (List.mem_cons_of_mem _ m)
      by_cases found : r.point=p
      · have id : r=Row.ofPoint tag p := (valid r List.mem_cons_self).trans (congrArg _ found)
        have room (q) (m : q∈ps) : Row.ofPoint tag q∈rs := (List.mem_cons.mp (sub _ (List.mem_cons_of_mem _ m))).resolve_left
          (fun e => (order.1 _ m).ne (congrArg Prod.fst ((found.symm.trans (congrArg Row.point e).symm))))
        rw [select,ite_eq_left found];exact congrArg₂ List.cons id (ih _ xsord.2 order.2 room right)
      · have oldP : Row.ofPoint tag p∈rs := (List.mem_cons.mp (sub _ List.mem_cons_self)).resolve_left (fun e => found (congrArg Row.point e).symm)
        have cmp : r.point.1≤p.1 := of_decide_eq_true (xsord.1 _ oldP)
        have avoid (q) (mq : q∈p::ps) : Row.ofPoint tag q∈rs :=
          (List.mem_cons.mp (sub _ mq)).resolve_left (fun eq => by
            have coords : q=r.point := congrArg Row.point eq
            rcases List.mem_cons.mp mq with rfl|m
            · exact found coords.symm
            · exact (order.1 _ m).not_ge (coords ▸ cmp))
        simp only [select,ite_eq_right found,ih _ xsord.2 t avoid right]

def matchChain (xss : List (List Row)) (chain : List Point) : TimeM ℕ (List Row) :=
  let all_ := combine xss
  let found := select all_.ret chain
  ⟨found.ret,all_.time+found.time+1⟩

theorem match_ok (tag : Point→ℕ) (xss : List (List Row)) (ys : List Point)
    (s : ∀ xs∈xss,Sorted xs) (t : ys.Pairwise (fun a b => a.1<b.1))
    (sub : ∀ p∈ys,Row.ofPoint tag p∈xss.flatten) (valid : ∀ a∈xss.flatten,a=Row.ofPoint tag a.point) :
    (matchChain xss ys).ret=ys.map (Row.ofPoint tag) ∧
      (matchChain xss ys).time≤(Nat.clog 2 xss.length+1)*(4*xss.flatten.length+xss.length+3) := by
  obtain ⟨eq,sort,work⟩ := combine_ok xss s
  have pay := select_work (combine xss).ret ys
  rw [eq.length_eq] at pay
  refine ⟨select_of tag _ _ sort t (fun p m => eq.mem_iff.mpr (sub _ m)) (fun a m => valid a (eq.mem_iff.mp m)),?_⟩
  change (combine xss).time+_+1≤_
  nlinarith only [work,pay,Nat.zero_le xss.length,Nat.zero_le (Nat.clog 2 xss.length)]

end DCH.Parametric.Outer.Catalog.RecordCatalog
