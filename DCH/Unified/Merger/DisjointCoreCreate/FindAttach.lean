module
public import DCH.Unified.Merger.DisjointCoreCreate.FindBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Archive Bridge
namespace Find

structure Pushed (x : Data) (p q : Loc) (f h k : Heap) (w : Word) (ss : List SiteData) : Prop where
  rows : ∃ z : SiteData, ∃ j u v, let o : OwnerRec := ⟨j,p,q,z.lo.vertex,z.hi.vertex⟩
    ChainAt f k w (z::ss) ∧ OwnerAt x z o ∧ Added h k (firstId ss) z o u v

variable {x : Data} {s : Frame} {p q a u v b : Loc} {f : Heap} {ss : List SiteData}

theorem push_runs (ls : ∀ b, Lane x s.heap b) (inc : x.hull ⊆ x.all)
    (pt : Partner x p q a u v b) (cur : ChainAt f s.heap (s.reg (lane p.side)) ss)
    (P : s.reg 14 = .ptr p.addr) (Q : s.reg 10 = .ptr q.addr)
    (A : s.reg 23 = .ptr a.addr) (U : s.reg 25 = .ptr u.addr)
    (V : s.reg 24 = .ptr v.addr) (B : s.reg 26 = .ptr b.addr) :
    ∃ t, (pushOwner p.side).Runs s t 144 (s.size+6) ∧
      Pushed x p q f s.heap t.heap (t.reg (lane p.side)) ss ∧
      ∀ i : Fin 51, i.val < 11 → i ≠ lane p.side → t.reg i = s.reg i := by
  let y := ((((((s.put 32 (s.reg 14)).put 33 (s.reg 10)).put 34 (s.reg 23)).put 35
    (s.reg 25)).put 36 (s.reg 24)).put 37 (s.reg 26)).put 38 (s.reg (lane p.side))
  have first : ((prepare p.side).toRoutine 8).Runs s y 13 s.size := by
    have ev : (prepare p.side).exec s = some y := by
      unfold y;cases p.side <;> rfl
    exact (Step.sound _ _ ev).1
  obtain ⟨l,r,_⟩ := mixed_mem pt.mixed
  have ra := read ls (inAll pt.left.mem.1)
  have rb := read ls (inAll pt.right.mem.2)
  have nodes : Nodes (block y) p q a b := ⟨P,Q,A,B,(read ls (inc l)).node,(read ls (inc r)).node,
    ra.node,rb.node⟩
  obtain ⟨m,z,j,go,ch,ok,add⟩ := prependOwner_runs pt nodes cur U V ra.ptr
    (read ls (inAll pt.left.mem.2)).ptr (read ls (inAll pt.right.mem.1)).ptr rb.ptr
  have two := RegisterMap.runs _ (Fin.natAddEmb 16) y.reg go
  rw [block,RegisterMap.store_gather] at two
  let w := RegisterMap.store (Fin.natAddEmb 16) y.reg m
  have three := rCopy_runs w 16 (lane p.side)
  let t := w.put (lane p.side) (w.reg 16)
  have ptr : t.reg (lane p.side) = m.reg 0 := by
    simp only [t,Store.put,Function.update_self]
    exact RegisterMap.inside (Fin.natAddEmb 16) y.reg m.reg 0
  have sz : w.size ≤ s.size+6 := two.output_size
  obtain ⟨_,_,_,_,_,_,lo,hi,_⟩ := ok.lines
  refine ⟨t,(Routine.seq_runs 8 first (Routine.seq_runs 8 two three)).mono le_rfl
    (max_le (by omega) (max_le le_rfl sz)),⟨z,j,u,v,?_⟩,?_⟩
  · dsimp only at lo hi ⊢
    rw [lo,hi,ptr];exact ⟨ch,ok,add⟩
  intro i lim ne
  have before_ : y.reg i = s.reg i := by
    simp only [y,Store.put,Function.update_apply]
    split_ifs <;> first | rfl | omega
  have away (k : Fin 35) : Fin.natAddEmb 16 k ≠ i := by
    intro e;have h := congrArg Fin.val e;change 16+k.val = i.val at h;omega
  have h : w.reg i = y.reg i := by
    apply RegisterMap.outside (S:=51) (Fin.natAddEmb 16) y.reg m.reg
    exact away
  exact (Function.update_of_ne ne ..).trans (h.trans before_)

end Find
end DCH.Unified.Merger.DisjointCoreCreate
