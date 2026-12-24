module

public import DCH.IntervalTree.SpanTest
public import DCH.IntervalTree.MaintainedPacking
import Mathlib.Tactic

/-! Stream the line activity records of an exposed fragment. Only the
two neighboring handles and their coordinates are needed outside it. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Cslib.Algorithms.Lean Envelope Sentinels Set

structure Arc where
  point : Point
  lo : EReal
  hi : EReal

def arcStream (prev next : Option Point) : List Point → TimeM ℕ (List Arc)
  | [] => ⟨[],1⟩
  | p::xs =>
    let z := arcStream (some p) next xs
    ⟨⟨p,lowerEnd p (xs.head?.or next),upperEnd p prev⟩::z.ret,z.time+8⟩

theorem arcStream_size (prev next : Option Point) (xs : List Point) :
    (arcStream prev next xs).ret.map Arc.point=xs ∧ (arcStream prev next xs).time=8*xs.length+1 := by
  induction xs generalizing prev with
  | nil => simp [arcStream]
  | cons p ps ih =>
    have ⟨seq,cost⟩ := ih (some p)
    simp [arcStream,seq,cost]; omega

theorem arcStream_geometry {S : Finset Point} (pre xs post : List Point)
    (seq : UpperChain S=pre++xs++post) (a : Arc) (mem : a ∈ (arcStream pre.getLast? post.head? xs).ret) :
    a.lo<a.hi ∧ a.point ∈ UpperChain S ∧ ∀ x : ℝ, x ∈ activity S a.point ↔ a.lo≤x ∧ (x:EReal)≤a.hi := by
  induction xs generalizing pre with
  | nil => contradiction
  | cons p xs ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · have cut : UpperChain S=pre++p::(xs++post) := by simpa [List.append_assoc] using seq
      have spec (x : ℝ) := line_endpoints pre p (xs++post) cut x
      have e : (xs++post).head?=xs.head?.or post.head? := by cases xs <;> rfl
      simp only [e] at spec
      have stored : p ∈ UpperChain S := cut ▸ (by simp)
      obtain ⟨v,w,l,strictly⟩ := upperVertex_exposed_interval (mem_upperChain.mp stored)
      obtain ⟨y,vy,yw⟩ := exists_between l
      obtain ⟨z,yz,zw⟩ := exists_between yw
      have fits (x : ℝ) (left : v<x) (right : x<w) : x ∈ activity S p := by
        intro q hq; by_cases eq : q=p
        · subst q; rfl
        · exact (strictly x ⟨left,right⟩ q hq eq).le
      exact ⟨((spec _).mp (fits y vy yw)).1.trans_lt ((EReal.coe_lt_coe_iff.mpr yz).trans_le
        ((spec _).mp (fits z (vy.trans yz) zw)).2),stored,spec⟩
    · apply ih (pre++[p]) (by simpa [List.append_assoc] using seq)
      simpa using tail

theorem arc_in_chunk {S : Finset Point} (pre xs post : List Point) (seq : UpperChain S=pre++xs++post)
    (a : Arc) (mem : a ∈ (arcStream pre.getLast? post.head? xs).ret) (c : EnvelopeChunk)
    (chunk : CorrectChunk S c) (same : c.lines=xs) :
    c.lo≤a.lo ∧ a.hi≤c.hi := by
  have ⟨wide,_,spec⟩ := arcStream_geometry pre xs post seq a mem
  have line : a.point ∈ c.lines := same ▸ (arcStream_size pre.getLast? post.head? xs).1 ▸ List.mem_map_of_mem mem
  let I : Range := ⟨a.lo,a.hi,wide.le⟩
  let z : BTree.Addressed.Site := ⟨0,0,encode c.lo,encode c.hi⟩
  have fit := (fits_iff z I wide).mpr (by
    intro x hx
    have act := (spec x).mpr hx
    obtain ⟨l,r⟩ := (chunk.2 x).mp ⟨_,line,act⟩
    exact ⟨strict.monotone l,strict.monotone r⟩)
  exact ⟨strict.le_iff_le.mp fit.1,strict.le_iff_le.mp fit.2⟩

end DCH.IntervalTree
