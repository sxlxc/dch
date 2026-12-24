module

public import DCH.Kinetic.ExternalInsert

/-! Charge owner-field updates and the duplicated rank traversal against
a further per-rank reserve. This retains stable addresses at logarithmic
amortized insertion cost in the fixed epoch. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Tournament Rebuild

def handleUnit (h : ℕ) := 4*h+25

def handleCredit {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h) (p d B : ℕ) :=
  s.credit P p d B + handleUnit h * reserve P.weight d (rankData s.blocks.get s.ranks)

theorem first_budget {ι} (g : ℕ) (hg : 0 < g) (rs : Buckets ι) :
    (plan g rs).first.length < g := by
  induction rs with
  | nil => exact hg
  | cons b bs ih =>
    simp only [plan]; split
    next hn => change b.length < g; omega
    next => exact ih

theorem insertLine_credit {K H D h t} (P : Primary K) {A : Instance H D} (s : Layer K A t h) (d : Directory h)
    (ok : s.OK P) (dir : d.OK (fun r => P.lines (s.blocks.get r)) (fun r => P.weight (s.blocks.get r)))
    (a : Point) (fresh : a ∉ s.live P) (p depth B : ℕ) (big : 1 ≤ p)
    (cap : s.ranks.flatten.length ≤ B) (room : ∀ i, ((plan (2^p) s.ranks).finish i).flatten.length ≤ B)
    (allocated : B ≤ s.ranks.flatten.length + s.free.length) (fit : ∀ b ∈ s.ranks, b.length < 2^p)
    (height : (carry P (2^p) (P.singleton a).ret (rankData s.blocks.get s.ranks)).buckets.length ≤ depth+1) :
    let g := 2^p
    let out := insertLine P s d g a
    ∃ v tab i, out.ret = some (v,tab,i) ∧
      out.time+handleCredit P v p depth B ≤ handleCredit P s p depth B+
        (joinUnit P p+issue P A h B+handleUnit h)*(depth+1)+2*g+P.factor+2 := by
  let g := 2^p
  let x := (P.singleton a).ret
  let bs := rankData s.blocks.get s.ranks
  let sel := plan g s.ranks
  let z := carry P g x bs
  let m := pushMass g P.weight (fun xs => (group P xs).ret) x bs
  let W := joinUnit P p+issue P A h B
  let seed := (winner s.secondary.events).ret
  obtain ⟨r,next,pick⟩ := List.exists_cons_of_ne_nil (plan_available g s.ranks s.free seed ((room seed).trans allocated))
  obtain ⟨v,run,_,_,cc⟩ := insertion_credit P s ok a fresh p depth B big cap room allocated fit height
  obtain ⟨v',run',_,shape,_,_⟩ := insert_observed P s ok a fresh g B cap room allocated
  have eq := Option.some.inj (run'.symm.trans run); subst v'
  let tab := d.install sel.retired r a
  let output := insertLine P s d g a
  have rr : output.ret = some (v,tab.ret,d.fresh) := by simp [output,insertLine,run,pick,sel,tab,g]
  refine ⟨v,tab.ret,d.fresh,rr,?_⟩
  have res : m + reserve P.weight depth z.buckets = reserve P.weight depth bs + (depth+1) := by
    have ht := carry_buckets P g x bs
    rw [ht] at height
    have bank := push_credit g P.weight (fun xs => (group P xs).ret) (group_weight P) depth x bs height
    rw [←ht,show P.weight x = 1 from P.leaf_weight a,Nat.mul_one] at bank; exact bank
  have wm : P.weight z.entry ≤ m := carry_coverage P g x bs
  have line : sel.retired.map s.blocks.get = z.retired := plan_retired P g s.blocks.get x _
  have sep : Apart P (x::bs.flatten) := by
    refine List.pairwise_cons.mpr ⟨?_,ok.apart⟩
    intro k hk; rw [show P.lines x = {a} from P.leaf_set _,Finset.disjoint_singleton_left]
    exact fun hm => fresh ((mem_blockUnion ..).2 ⟨k,hk,hm⟩)
  have wei : P.weight z.entry = 1+massOf P.weight z.retired := by
    simpa only [show P.weight x = 1 from P.leaf_weight _] using (carry_entry P g x bs sep).2
  have mems : (sel.retired.flatMap d.handles.get).length = massOf P.weight z.retired := by
    rw [←line]; simp [massOf,List.length_flatMap,Function.comp_def,dir.sizes]
  have count : sel.retired.length ≤ massOf P.weight z.retired := by
    have same : sel.retired.length = z.retired.length := by simpa using congrArg List.length line
    obtain ⟨tail,prior,_⟩ := carry_partition P g x bs
    rw [same]; simpa [massOf] using List.sum_le_sum (l := z.retired) (f := fun _ => 1) (g := P.weight)
      (fun k hk => ok.positive k (prior ▸ List.mem_append_left _ hk))
  have levels := levels_paid g (Nat.pow_le_pow_right (by decide : 0<2) big) s.ranks
  have terminal : sel.first.length+1 ≤ g := first_budget g (pow_pos (by decide) _) s.ranks
  have tabtime := (d.install_spec sel.retired r a).2.2.2.2
  change tab.time = _ at tabtime
  have exactTime : output.time = (s.insert P g a).time+tab.time+sel.retired.length+1+
      (sel.first.length+1)+2*(sel.retired.length+sel.levels+1) := by simp [output,insertLine,run,pick,sel,g,tab]
  have charged : output.time ≤ (s.insert P g a).time + handleUnit h*m+g := by
    change sel.levels ≤ sel.retired.length at levels
    rw [exactTime,tabtime,mems]
    have capm : sel.retired.length+1 ≤ m := by omega
    have fee := Nat.mul_le_mul_left (4*h+3) capm
    have hi := Nat.mul_le_mul_left (3*h+5) (show 1 ≤ m by omega)
    have hh := Nat.mul_le_mul_left (4*h) capm
    unfold handleUnit
    nlinarith
  have store := congrArg (handleUnit h * ·) res
  change handleUnit h*(m+reserve P.weight depth z.buckets) = handleUnit h*(reserve P.weight depth bs+(depth+1)) at store
  rw [Nat.mul_add,Nat.mul_add] at store
  unfold handleCredit
  rw [shape]
  change output.time + (v.credit P p depth B+handleUnit h*reserve P.weight depth z.buckets) ≤
    (s.credit P p depth B+handleUnit h*reserve P.weight depth bs)+(W+handleUnit h)*(depth+1)+2*g+P.factor+2
  change (s.insert P g a).time+v.credit P p depth B ≤ s.credit P p depth B+W*(depth+1)+g+P.factor+2 at cc
  rw [Nat.add_mul]; omega

end DCH.Kinetic
