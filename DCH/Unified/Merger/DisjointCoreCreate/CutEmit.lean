module
public import DCH.Unified.Merger.DisjointCoreCreate.Extract
public import DCH.Unified.Merger.DisjointCoreCreate.CutReverse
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

open SymbolicCreate
open TieBookWrapper (Split rightRead)
namespace Cuts

variable {s : Mem} {g f : Heap} {cs : List Cut}

def savePoint (src dst : Fin 16) : Micro :=
  .seqList [.read src 0 10,.read src 1 11,.read src 2 12,.alloc dst,
    .write dst 0 10,.write dst 1 11,.write dst 2 12]

def saved (s : Mem) (dst : Fin 16) (j : ℕ) (p : TaggedPoint) : Mem :=
  ⟨((((s.put 10 (.scalar p.pt.1)).put 11 (.scalar p.pt.2)).put 12
    (.scalar p.tag.code)).put dst (.ptr j)).reg,s.heap.insert j (cutPointRow p)⟩

theorem savePoint_runs {v : Loc} {src dst : Fin 16} (cur : s.reg src = .ptr v.cache)
    (pt : TaggedPointRow s.heap v.cache v.point) (dest : dst = 13 ∨ dst = 14)
    (ne : src ≠ 10 ∧ src ≠ 11) :
    ((savePoint src dst).toRoutine 8).Runs s
      (saved s dst (s.heap.keys.sup Nat.succ) v.point) 13 (s.size+1) := by
  obtain ⟨_,rd,x,y,z⟩ := pt
  have ev : (savePoint src dst).exec s = some (saved s dst (s.heap.keys.sup Nat.succ) v.point) := by
    rcases dest with rfl|rfl <;>
      simp +decide [savePoint,Step.seqList,Step.exec,saved,Store.put,cur,rd,x,y,z,ne.1,ne.2] <;>
      congr 1 <;> funext k <;> fin_cases k <;> rfl
  exact (Step.sound _ 8 ev).1

def finishCut : Micro := .seqList [.read 1 2 1,.alloc 9,.write 9 0 13,.write 9 1 14,
  .write 9 2 2,.write 9 7 2,.copy 9 2]

def emit : TieBookWrapper.Code := .seq 8 ((savePoint 7 14).toRoutine 8)
  (.seq 8 ((savePoint 3 13).toRoutine 8) (finishCut.toRoutine 8))

theorem emit_runs {l r : Loc} {i : ℕ} {row : Row} (x : Split s.heap g f)
    (a : Tape g (s.reg 2) cs true) (cur : s.reg 1 = .ptr i) (lk : f.lookup i = some row)
    (left : s.reg 3 = .ptr l.cache) (right : s.reg 7 = .ptr r.cache)
    (lp : TaggedPointRow f l.cache l.point) (rp : TaggedPointRow f r.cache r.point) :
    ∃ t h j u v, emit.Runs s t 41 (s.size+3) ∧ Split t.heap h f ∧
      Tape h (t.reg 2) (⟨j,{l with cache := u},{r with cache := v},noHits⟩::cs) true ∧
      t.reg 0 = s.reg 0 ∧ t.reg 1 = row 2 ∧ t.reg 4 = s.reg 4 := by
  have lift_ {h k : Heap} (sp : Split h k f) {v : Loc} (p : TaggedPointRow f v.cache v.point) :
      TaggedPointRow h v.cache v.point := by
    obtain ⟨_,rd,q⟩ := p
    rw [sp.eq];exact ⟨_,rightRead sp.sep rd,q⟩
  let v := s.heap.keys.sup Nat.succ
  let y := saved s 14 v r.point
  have one := savePoint_runs right (lift_ x rp) (dst:=14) (Or.inr rfl) (by decide)
  obtain ⟨fr,n⟩ := x.fresh (i:=v) (fresh_notMem_heap _)
  have xy : Split y.heap _ f := x.insert n (cutPointRow r.point)
  let u := y.heap.keys.sup Nat.succ
  let z := saved y 13 u l.point
  have two := savePoint_runs (s:=y) (src:=3) left (lift_ xy lp) (dst:=13) (Or.inl rfl) (by decide)
  obtain ⟨fl,m⟩ := xy.fresh (i:=u) (fresh_notMem_heap _)
  have xz : Split z.heap _ f := xy.insert m (cutPointRow l.point)
  let j := z.heap.keys.sup Nat.succ
  let c : Cut := ⟨j,{l with cache := u},{r with cache := v},noHits⟩
  let t : Mem := ⟨(((z.put 1 (row 2)).put 9 (.ptr j)).put 2 (.ptr j)).reg,
    z.heap.insert j (cutRow c (s.reg 2) (s.reg 2))⟩
  have ev : finishCut.exec z = some t := by
    have rd : z.heap.lookup i = some row := by rw [xz.eq];exact rightRead xz.sep lk
    have pos : z.reg 1 = .ptr i := cur
    simp +decide [finishCut,Step.seqList,Step.exec,t,j,Store.put,pos,rd]
    congr 1
    funext k;fin_cases k <;> rfl
  obtain ⟨fc,k⟩ := xz.fresh (i:=j) (fresh_notMem_heap _)
  have run := Routine.seq_runs 8 one (Routine.seq_runs 8 two (Step.sound _ 8 ev).1)
  have sy : y.size ≤ s.size+1 := one.output_size
  have sz : z.size ≤ y.size+1 := two.output_size
  refine ⟨t,_,j,u,v,run.mono le_rfl ?_,xz.insert k _,a.cons (c:=c) rfl fr fl fc,rfl,rfl,rfl⟩
  change max (s.size+1) (max (y.size+1) (z.size+1)) ≤ _
  omega

end Cuts
end DCH.Unified.Merger.DisjointCoreCreate
