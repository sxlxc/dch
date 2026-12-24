module

public import DCH.Unified.Merger.PosState.Parents
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

namespace Trees
open SiteWorklistFast (FastSite Owns)
open FingerTree24Mut (Item)

variable {raw h g u tree : Rows 10} {I : Inputs} {xs ys : List Site}
  {d : Directory} {root k : ℕ} {loc : LocatorTable} {b : Bool} {x : FastSite}

theorem contains (v : View d root I loc k h xs ys) (o : DirectLinks.Overlay raw h (xs ++ ys))
    (rev : Reverse.Change true (xs ++ ys) h g)
    {w : Word} {is : List Item} {q : ℕ} (sh : Splitter.OpenShape w is q tree)
    (inc : Seed.Contains tree raw) : Seed.Contains tree g := by
  obtain ⟨u,ov,l,r⟩ := v.lanes
  have par (i) (m : i ∈ tree) : ∃ j ∈ tree, fieldAt h i 2 = .ptr j := by
    obtain ⟨j,⟨a,lk,ptr⟩,hit⟩ := parents sh i m
    obtain ⟨b,rd,eq⟩ := o.low (inc _ _ lk)
    exact ⟨j,hit,by rw [at_read rd,eq 2 (by decide),ptr]⟩
  have cache (a) (m : a ∈ xs ++ ys) : a.cache ∉ tree := by
    intro hit
    obtain ⟨j,_,ptr⟩ := par _ hit
    have bad {z : PerturbCmp.TaggedPoint} (p : SymbolicApply.TaggedPointRow u a.cache z) :
        False := by
      obtain ⟨_,lk,_,_,tag⟩ := p
      obtain ⟨_,rd,eq⟩ := ov.low lk
      rw [at_read rd,eq 2 (by decide),tag] at ptr
      contradiction
    rcases List.mem_append.mp m with m|m
    · exact bad (l.tagged a m).2
    exact bad (r.tagged a m).2
  intro i row lk
  obtain ⟨j,hit,ptr⟩ := par _ (Finmap.mem_of_lookup_eq_some lk)
  have outside : i ∉ addresses (xs ++ ys) := by
    intro m
    obtain ⟨a,ma,z⟩ := List.mem_flatMap.mp m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at z
    rcases z with rfl|rfl
    · obtain ⟨_,_,rd,_,e,_⟩ := o.back a ma
      rw [at_read rd,e] at ptr
      exact cache _ ma (Word.ptr.inj ptr ▸ hit)
    exact cache _ ma (Finmap.mem_of_lookup_eq_some lk)
  have diff : i ∉ (xs++ys).map Site.node := by
    intro m
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    rcases List.mem_append.mp ma with m|m
    · obtain ⟨_,rd,tag,_⟩ := (lane_nodes l).2 a m
      rw [at_read ((ov.outside _ outside).trans rd),tag] at ptr
      contradiction
    obtain ⟨_,rd,tag,_⟩ := (lane_nodes r).2 a m
    rw [at_read ((ov.outside _ outside).trans rd),tag] at ptr
    contradiction
  rw [rev.other _ diff,o.outside _ outside];exact inc _ _ lk

end Trees

end DCH.Unified.Merger.PosState
