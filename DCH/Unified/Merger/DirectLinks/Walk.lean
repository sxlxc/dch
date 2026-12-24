module

public import DCH.Unified.Merger.DirectLinks.Back
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Back
open Splice

variable {h g k : Rows 10} {s : State} {cs : List Cell} {bs rs xs : List ℕ} {w : Word}

theorem loop_runs (src : Splice.Linked s.heap w cs) (nd : (cs.map Cell.addr).Nodup)
    (diff : ∀ i ∈ cs.map Cell.addr, Word.ptr i ≠ w) (len : bs.length = cs.length)
    (path : Spine 4 s.heap (s.reg 12) (bs ++ rs))
    (cur : s.reg 10 = first cs w) (stop : s.reg 22 = w) :
    ∃ t, loop.Runs s t (13*cs.length+1) s.size ∧ Effect s.heap t.heap (cs.map Cell.addr) ∧
      Wired t.heap (s.reg 11) cs bs ∧ t.reg 10 = w ∧
      t.reg 11 = last (s.reg 11) (cs.map Cell.addr) ∧ t.reg 3 = last (s.reg 3) bs ∧ Stay s t := by
  induction cs generalizing s bs with
  | nil =>
    cases bs with
    | cons => simp at len
    | nil =>
      exact ⟨s,whileNeq_done (cur.trans stop.symm),⟨rfl,fun _ _ => rfl,
        fun _ r l => ⟨r,l,fun _ _ _ => rfl⟩⟩,trivial,cur,rfl,rfl,fun _ _ _ _ _ => rfl⟩
  | cons a cs ih =>
    cases bs with
    | nil => simp at len
    | cons i bs =>
      obtain ⟨⟨r,lk,_,nx⟩,tl⟩ := src
      obtain ⟨node,v,rd,tail⟩ := path
      obtain ⟨u,go,e,pr,bp,pt,save,n,head',stay⟩ := tick_runs (i:=a.addr) cur node lk rd
      rw [List.map_cons,List.nodup_cons] at nd
      have end' : u.reg 22 = w := (stay _ (by decide) (by decide) (by decide) (by decide)).trans stop
      have neq : s.reg 10 ≠ s.reg 22 := by
        rw [cur,stop];exact diff _ (.head _)
      obtain ⟨t,run,f,wired,out,l,b,z⟩ := ih (s:=u) (bs:=bs) (e.links tl) nd.2
        (fun _ m => diff _ (.tail _ m)) (by simpa using len) (by rw [n];exact e.spine tail)
        (pt.trans nx) end'
      have keep := f.keep _ nd.1
      rw [save] at wired l
      rw [head'] at b
      refine ⟨t,(whileNeq_step neq go run).mono (by rw [List.length_cons];omega)
        (by simpa using go.output_size),⟨f.keys.trans e.keys,?_,?_⟩,
        ⟨by simpa only [fieldAt,keep] using pr,by simpa only [fieldAt,keep] using bp,wired⟩,
        out,l,b,fun j x y q m => (z j x y q m).trans (stay j x y q m)⟩
      · intro j m
        simp only [List.map_cons,List.mem_cons,not_or] at m
        exact (f.keep _ m.2).trans (e.keep _ (by simpa using m.1))
      intro j row old
      obtain ⟨v,k,x⟩ := e.same _ _ old
      obtain ⟨r,rd,y⟩ := f.same _ _ k
      exact ⟨r,rd,fun a i j => (y a i j).trans (x a i j)⟩

end Back

end DCH.Unified.Merger.DirectLinks
