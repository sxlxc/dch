module

public import DCH.Unified.Merger.MergerInit.Head
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Native

open Packed Gaps
variable {s t u : S} {f : Rows 10} {xs : List Packed.Cell}

theorem bands_runs {acc : List Band} (ok : Good f s) (a : Fin 10) (m : (a,2) ∈ Init.fields)
    (bs : List Band) (read : Reads f (s.reg 0) (bs.flatMap Packed.band))
    (prev : Records s.g (hdr s a) acc) :
    let n := (bs.flatMap Band.gaps).length
    ∃ t, Run f (bands a) s t (275*n+1) (11*n) ∧ Others a s t ∧
      Records t.g (hdr t a) (acc ++ bs) := by
  induction bs generalizing s acc with
  | nil =>
    have e : s.reg 0 = .nil := by generalize s.reg 0 = w at read ⊢;cases read;rfl
    exact ⟨s,ok.stop e,fun _ _ _ _ => rfl,by simpa using prev⟩
  | cons b bs ih =>
    rw [List.flatMap_cons] at read
    have ne : s.reg 0 ≠ s.reg 8 := by
      rw [ok.nil]
      cases e : b.lo <;> simp [Packed.band,e,Packed.column] at read <;>
        obtain ⟨i,_,p,_⟩ := fetch read <;> simp [p]
    obtain ⟨v,go,k,r,tail⟩ := band_runs ok a m b read (bands_low bs 4 (by decide)) prev
    obtain ⟨t,run,q,z⟩ := ih go.ok tail r
    have l : b.gaps.length = 2*b.exits.length+1 := split_length ..
    refine ⟨_,(go.more run ne).mono ?_ ?_,k.trans q,by simpa using z⟩
    all_goals rw [List.flatMap_cons,List.length_append,l];omega

def cutLoop (a : Fin 10) := repeatWhileNeq 0 8 8 (seq pair ((link a 11 10 8).toRoutine 8))

theorem cuts_runs {acc : List SymShortcut} (ok : Good f s) (a : Fin 10) (m : (a,2) ∈ Init.fields)
    (cs : List SymShortcut) (read : Reads f (s.reg 0) (cs.map Packed.cut))
    (prev : CutRows s.g (hdr s a) acc) :
    ∃ t, Run f (cutLoop a) s t (63*cs.length+1) (3*cs.length) ∧ Others a s t ∧
      CutRows t.g (hdr t a) (cs.reverse ++ acc) := by
  induction cs generalizing s acc with
  | nil =>
    have e : s.reg 0 = .nil := by generalize s.reg 0 = w at read ⊢;cases read;rfl
    exact ⟨s,ok.stop e,fun _ _ _ _ => rfl,prev⟩
  | cons c cs ih =>
    rw [List.map_cons] at read
    obtain ⟨i,_,ptr,_⟩ := fetch read
    obtain ⟨v,go,p,tail⟩ := pair_runs ok read
    obtain ⟨u,run,h,e,j,r,z,lk,x,y,b,_⟩ := link_runs go.ok a m 11 10 8 (by decide)
      p.x.valid p.y.valid (by rw [go.ok.nil];simp [Valid])
    have step := go.then run
    have ne : port a ≠ 25 := by simp [Init.fields] at m;rcases m with rfl|rfl|rfl|rfl <;> decide
    have next : CutRows u.g (hdr u a) (c::acc) := by
      obtain ⟨ids,head,rest⟩ := prev.mono step.inc
      obtain ⟨l,a₁,r₁,v₁,f₁⟩ := p.x
      obtain ⟨k,a₂,r₂,v₂,f₂⟩ := p.y
      refine ⟨j::ids,z,⟨r,l,k,lk,x.trans a₁,y.trans a₂,?_,⟨r₁,run.inc _ _ v₁,f₁⟩,
        ⟨r₂,run.inc _ _ v₂,f₂⟩⟩,rest⟩
      rw [b,hdr,p.keep.top _ (by simp [port]) ne];exact head
    obtain ⟨t,last,q,row⟩ := ih run.ok (by rw [e];exact tail) next
    refine ⟨_,(step.more last (by simp [ptr,ok.nil])).mono ?_ ?_,
      ((p.keep.top.other _).trans h).trans q,by simpa using row⟩
    all_goals rw [List.length_cons];omega

end Native
end DCH.Unified.Merger.MergerInit
