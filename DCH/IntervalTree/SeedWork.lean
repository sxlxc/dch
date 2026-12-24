module

public import DCH.IntervalTree.SeedQueries
import Mathlib.Tactic

/-! Epoch construction takes quasilinear time and linear space in the
total enumerated input size. Router materialization and every insertion
into a resident heap are included in the initialization cost. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Cslib.Algorithms.Lean Parametric BTree Kinetic
open scoped Classical

def Layout.size {ν : Type*} : Layout ν → ℕ
  | .stop => 1
  | .slot _ l => 1+l.size
  | .cut _ l r => 1+l.size+r.size

@[simp] theorem Layout.decoded_size {ν} (l : Layout ν) : (Sentinels.decoded l).size = l.size := by
  induction l <;> simp_all [Sentinels.decoded,size]

theorem Layout.names_length {ν} (l : Layout ν) : l.names.length ≤ l.size := by
  induction l <;> simp_all [names,size] <;> omega

theorem BTree.Cached.page_size {α ν} (p : Page ℝ α) (child : α → Route ν) :
    (p.route child).layout.size+1 = (p.entries.map (fun c => (child c).layout.size+1)).sum := by
  induction p with
  | tip => simp [Page.route,Page.entries]
  | fork k l r il ir => simp only [Page.route,Page.entries,Route.layout,Layout.size,List.map_append,List.sum_append]; omega

theorem BTree.Cached.route_size (h : ℕ) (t : Cached.Tree h) :
    (Cached.route h t).layout.size+1 = Cached.nodes h t+2*(Cached.keys h t).length := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change 1+_+1 = (1+_)+2*(List.flatMap _ t.entries).length
    have page := Cached.page_size t.dir.page (fun c => Cached.route h c.data)
    have all (cs : List (Child (Cached.Tree h))) :
        (cs.map (fun c => (Cached.route h c.data).layout.size+1)).sum =
          (cs.map (fun c => Cached.nodes h c.data)).sum+2*(cs.flatMap (fun c => Cached.keys h c.data)).length := by
      induction cs with
      | nil => rfl
      | cons c cs tail =>
        simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]; rw [tail,ih]; rw [Nat.mul_add]; omega
    change _+1 = (t.entries.map _).sum at page
    rw [all] at page; omega

theorem BTree.Cached.Root.layout_size {g} (hg : 2≤g) (t : Cached.Root) (vt : t.Valid g) : t.layout.size ≤ 4*t.keys.length+2 := by
  cases t with
  | empty => rfl
  | live h t =>
    have one := Cached.route_size h t
    have two := (Cached.Root.bounds hg (.live h t) vt).2.1
    change Cached.nodes h t ≤ 2*(Cached.keys h t).length at two
    change (Cached.route h t).layout.size ≤ 4*(Cached.keys h t).length+2; omega

namespace Seed
variable {H : Type} {D : ℕ → ℕ}

def build (hp : VerticalHeap H D) (g : ℕ) (rs : List Install.Report) : TimeM ℕ (Resident (SecondaryStore.State H)) :=
  let xs := Install.addressStream rs
  let root := Sentinels.tree g xs
  let l := Sentinels.decoded root.ret.layout
  let out := Install.run hp (l.resident fun _ => SecondaryStore.empty hp) rs
  ⟨out.ret,root.time+out.time+8*l.size+10*rs.length+8*xs.length+14⟩

theorem build_ret (hp : VerticalHeap H D) (g : ℕ) (rs : List Install.Report) : (build hp g rs).ret = (populate hp g rs).ret := rfl

theorem initial_credit (hp : VerticalHeap H D) {ν} (l : Layout ν) :
    Install.credit hp l (fun _ => SecondaryStore.empty hp) = 0 := by
  simp [Install.credit,SecondaryStore.credit,SecondaryStore.empty,hp.empty_credit,Rebuild.Epoch.potential,Rebuild.bank]

/-- The charged work includes scanning the report stream, encoding its
endpoints, creating resident records and inserting all line occurrences. -/
theorem build_work {j : ℕ} (hj : 256≤j) (hp : VerticalHeap H D) (bs : Finset (Finset Point))
    (mass : ∑ B ∈ bs, B.card ≤ 2^(j+1)) :
    let N := ∑ B ∈ bs, B.card
    let h := chunkSize j
    let rs := Install.reports bs h
    let g := degree j
    (build hp g rs).time+Install.credit hp (layout g rs) (table hp g rs) ≤
      (N+1)*(12*hp.factor+500)*j := by
  let N := ∑ B ∈ bs, B.card
  let h := chunkSize j
  let rs := Install.reports bs h
  let xs := Install.addressStream rs
  let g := degree j
  let t := (Sentinels.tree g xs).ret
  let l := layout g rs
  let m := table hp g rs
  obtain ⟨deg,_,pos,small,_⟩ := epoch_parameters hj
  have vr : t.Valid g := (Sentinels.tree_keys deg xs).1
  have ⟨chunks,lines,input⟩ := Install.reports_bounds bs h pos
  change (rs.flatMap Install.Report.lines).length ≤ N at input
  have nr : rs.length ≤ N := lines.trans input
  have nx : xs.length ≤ 2*N := (Install.addressStream_size rs).trans (Nat.mul_le_mul_left 2 nr)
  have fit : xs.length+2 ≤ 2^(j+6) := by
    change N ≤ _ at mass
    rw [show j+6 = j+1+5 by omega,pow_add]; have : 1 ≤ 2^(j+1) := Nat.one_le_pow _ _ (by decide)
    omega
  have keySize : t.keys.length ≤ xs.length+2 := by
    have ks := Cached.Root.run_size deg ((xs.map Sentinels.finite)++[-1,1]); change t.keys.length ≤ _ at ks
    simpa only [List.length_append,List.length_map,List.length_cons,List.length_nil] using ks
  have ep := epoch_endpoint_work hj ((xs.map Sentinels.finite)++[-1,1]) (by simpa using fit)
  change (Sentinels.tree g xs).time ≤ _ at ep
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil] at ep
  have layoutSz : l.size ≤ 4*t.keys.length+2 := by change (Sentinels.decoded t.layout).size ≤ _; rw [Layout.decoded_size]; exact t.layout_size deg vr
  have depth : l.depth ≤ 12*j := by
    change (Sentinels.decoded t.layout).depth ≤ _
    rw [Sentinels.decoded_depth]
    obtain ⟨log,clog,n,_⟩ := epoch_logs hj (keySize.trans fit)
    apply (t.depth_bound deg vr).trans
    change _*(Nat.clog 2 (2*degree j)+1) ≤ _
    rw [clog]
    nlinarith [Nat.mul_le_mul_left (Nat.log (degree j) t.keys.length+2) (show degreeLog j+1+1 ≤ 3*degreeLog j by omega)]
  have un : l.names.Nodup := by change (Sentinels.decoded t.layout).names.Nodup; rw [Sentinels.decoded_names]; exact t.names_unique vr
  have size (u) : (Install.contents m u).card ≤ N := by
    have eq := (populated deg hp bs h).2.2 u
    rw [←Install.reports_contents] at eq
    have incl : Install.additions l rs u ⊆ (rs.flatMap Install.Report.lines).toFinset := by
      intro p hp; obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hp)
      exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r,(List.mem_filter.mp hr).1,mem⟩)
    exact (congrArg Finset.card eq) ▸ (Finset.card_le_card incl).trans ((List.toFinset_card_le _).trans input)
  have price := Install.run_cost hp l un (fun _ => SecondaryStore.empty hp) (fun _ => SecondaryStore.empty_ok hp) rs N (2*h) size chunks
  rw [initial_credit] at price
  have exp : j+1 ≤ 2^(j+1) := Nat.le_of_lt (Nat.lt_pow_self (by decide))
  have log : logBudget (N+2*h) ≤ 2*j := by
    have enough : N+2*h+1 ≤ 2^(j+3) := by
      rw [show j+3 = j+1+2 by omega,pow_add]; change N ≤ _ at mass; change h ≤ j at small; omega
    have := Nat.clog_le_of_le_pow enough; unfold logBudget; omega
  change (Sentinels.tree g xs).time+(populate hp g rs).time+8*l.size+10*rs.length+8*xs.length+14+Install.credit hp l m ≤ _
  change (populate hp g rs).time+Install.credit hp l m ≤ _ at price
  have part := Nat.mul_le_mul nr (show 3*l.depth+4 ≤ 37*j by omega)
  have per := Nat.mul_le_mul_left (6*hp.factor+29) log
  have one := Nat.mul_le_mul input (show (6*hp.factor+29)*logBudget (N+2*h)+1 ≤ (12*hp.factor+59)*j by nlinarith)
  have ept := Nat.mul_le_mul_right (100*j) (show xs.length+(0+1+1) ≤ 2*(N+1) by omega)
  have c := show 8*l.size+10*rs.length+8*xs.length+14 ≤ 120*(N+1) by omega
  have nj := Nat.mul_le_mul_left (120*(N+1)) (show 1 ≤ j by omega)
  change _ ≤ (N+1)*(12*hp.factor+500)*j
  ring_nf at ep price part one ept c nj ⊢; omega

end Seed
end DCH.IntervalTree
