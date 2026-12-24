module

public import DCH.IntervalTree.SeedWork
import Mathlib.Tactic

/-! The secondary populations summed over the physical tree are at most
the number of reported line occurrences. This gives linear resident
space even when the same line is reported more than once. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Cslib.Algorithms.Lean Parametric BTree Kinetic
open scoped Classical

def Resident.space {H : Type} (words : H → ℕ) : Resident H → ℕ
  | .stop => 1
  | .slot h s => 1+words h+s.space words
  | .cut _ l r => 1+l.space words+r.space words

theorem Resident.space_eq {ν : Type*} {H : Type} (l : Layout ν) (m : ν → H) (w : H → ℕ) :
    (l.resident m).space w = l.size+(l.names.map (fun u => w (m u))).sum := by
  induction l <;> simp_all [Layout.size,Layout.names,Layout.resident,space] <;> omega

namespace Install
variable {ν : Type*}

theorem total_additions (l : Layout ν) (keys : List ν) (unique : keys.Nodup) (rs : List Report) :
    (keys.map (fun u => (additions l rs u).card)).sum ≤ (rs.flatMap Report.lines).length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have delta (ks : List ν) (un : ks.Nodup) :
        (ks.map (fun u => (additions l (r::rs) u).card)).sum ≤
          (ks.map (fun u => (additions l rs u).card)).sum + if (l.canonical r.range).ret ∈ ks.map some then r.lines.length else 0 := by
      induction ks with
      | nil => simp
      | cons u ks tail =>
        obtain ⟨new,nd⟩ := List.nodup_cons.mp un
        have next := tail nd
        simp only [List.map_cons,List.sum_cons,List.mem_cons]
        by_cases yes : (l.canonical r.range).ret = some u
        · have no : (l.canonical r.range).ret ∉ ks.map some := by simpa [yes] using new
          rw [ite_eq_left (Or.inl yes),add_cons,ite_eq_left yes]
          rw [ite_eq_right no] at next
          have one := Finset.card_union_le r.lines.toFinset (additions l rs u)
          have sz := List.toFinset_card_le r.lines
          omega
        · simp only [add_cons,yes,ite_false,Finset.empty_union,false_or] at *
          omega
    have inc := delta keys unique
    simp only [List.flatMap_cons,List.length_append]
    split at inc <;> omega

end Install

namespace Seed
variable {H : Type} {D : ℕ → ℕ}

def words (hp : VerticalHeap H D) (s : SecondaryStore.State H) := hp.space s.heap+s.members.size+2

theorem build_space {g : ℕ} (hg : 2≤g) (hp : VerticalHeap H D) (bs : Finset (Finset Point)) (h : ℕ) (pos : 0<h) :
    let rs := Install.reports bs h
    ((build hp g rs).ret.space (words hp)) ≤ (2*hp.factor+4)*(9*(∑ B ∈ bs, B.card)+10) := by
  let rs := Install.reports bs h
  let xs := Install.addressStream rs
  let t := (Sentinels.tree g xs).ret
  let l := layout g rs
  let m := table hp g rs
  let N := ∑ B ∈ bs, B.card
  obtain ⟨state,valid,content⟩ := populated hg hp bs h
  have un : l.names.Nodup := by
    change (Sentinels.decoded t.layout).names.Nodup; rw [Sentinels.decoded_names]; exact t.names_unique (Sentinels.tree_keys hg xs).1
  have reports := Install.reports_bounds bs h pos
  have nx : xs.length ≤ 2*N := (Install.addressStream_size rs).trans (Nat.mul_le_mul_left 2 (reports.2.1.trans reports.2.2))
  have nk := Cached.Root.run_size hg ((xs.map Sentinels.finite)++[-1,1])
  change t.keys.length ≤ _ at nk
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil] at nk
  have sz := t.layout_size hg (Sentinels.tree_keys hg xs).1
  have ls : l.size ≤ 8*N+10 := by change (Sentinels.decoded t.layout).size ≤ _; rw [Layout.decoded_size]; omega
  have nm := l.names_length
  have pop : (l.names.map (fun u => (Install.additions l rs u).card)).sum ≤ N :=
    (Install.total_additions l _ un rs).trans reports.2.2
  have per (u : NodeName) : words hp (m u) ≤ (2*hp.factor+3)*((Install.additions l rs u).card+1) := by
    have v := SecondaryStore.space_bound hp (valid u)
    have eq : (m u).epoch.live = (Install.additions l rs u).card := (valid u).2.1.symm.trans
      (congrArg Finset.card ((content u).trans (Install.reports_contents l bs h u).symm))
    rw [←eq]; exact v
  have sum (ns : List NodeName) : (ns.map (fun u => words hp (m u))).sum ≤
      (2*hp.factor+3)*((ns.map (fun u => (Install.additions l rs u).card)).sum+ns.length) := by
    induction ns with
    | nil => simp
    | cons u us ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      have sub := Nat.add_le_add (per u) ih
      nlinarith
  change (build hp g rs).ret.space (words hp) ≤ _
  rw [build_ret,state,Resident.space_eq]
  have price := sum l.names
  have total := Nat.mul_le_mul_left (2*hp.factor+3) (show (l.names.map (fun u => (Install.additions l rs u).card)).sum+l.names.length ≤ 9*N+10 by omega)
  change l.size+(l.names.map (fun u => words hp (m u))).sum ≤ (2*hp.factor+4)*(9*N+10)
  nlinarith

end Seed
end DCH.IntervalTree
