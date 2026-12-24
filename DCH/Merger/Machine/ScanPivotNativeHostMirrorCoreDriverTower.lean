module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverBlocks
import Mathlib.Tactic

/-! Install a complete tower in linear time. Each tier pays its two constant-size endpoint scans from the nonempty digits. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Driver
open Shadow Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic

variable {k j u : Storage} {b : FBody} {w : Word} {n m : ℕ}

theorem rise (seg : Segment h xs) (t : Tower Ptr n) (cov : Covers xs (values false t)) :
    ∃k w z,Made xs h (.rise t) k w z ∧ z≤91*(values false t).length+1 := by
  induction t generalizing h with
  | empty => exact ⟨_,_,_,end_case _ (fun _ => rfl),by simp [Dynamic.values,Dynamic.view]⟩
  | single a =>
    simp only [Dynamic.values,Dynamic.view,List.flatMap_cons,List.flatMap_nil,List.append_nil] at cov ⊢
    obtain ⟨j,u,z,child,pay⟩ := down h a cov
    obtain ⟨k,w,run⟩ := jump_case (b:=.rise (.single a)) (fun _ => rfl) child
    exact ⟨k,w,_,run,by omega⟩
  | tier l r m ih =>
    have eq := values_join false l r m
    change values false (.tier l r m)=_ at eq
    rw [eq] at cov ⊢
    obtain ⟨cl,rest⟩ := cov.parts
    obtain ⟨cm,cr⟩ := rest.parts
    have lp : l.rows≠[] := by have := l.small;intro e;rw [e,List.length_nil] at this;omega
    have rp : r.rows≠[] := by have := r.small;intro e;rw [e,List.length_nil] at this;omega
    have low := cl _ (List.mem_of_getLast? (last_digit l.rows lp).1)
    have right := cr _ (List.mem_of_head? (last_digit r.rows rp).2)
    obtain ⟨j,v,i,a,x⟩ := stripe h _ cl
    obtain ⟨u,z,o,b,y⟩ := ih (more seg a.run.keeps) cm
    obtain ⟨q,w,p,c,fee⟩ := stripe u _ cr
    obtain ⟨k,root,run⟩ := tier_case (b:=.rise (.tier l r m))
      (fun _ e => by rw [shape,previous_more seg right e]) low (previous seg right) a b c
    refine ⟨k,root,_,run,?_⟩
    have leftSize := List.length_pos_of_mem (List.mem_of_getLast? (last_digit l.rows lp).1)
    have rightSize := List.length_pos_of_mem (List.mem_of_head? (last_digit r.rows rp).2)
    rw [List.length_append,List.length_append]
    omega

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
