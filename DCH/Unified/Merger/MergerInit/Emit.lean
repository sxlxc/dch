module

public import DCH.Unified.Merger.MergerInit.Arena
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Sweep

open Machine Ray Gaps

def single (i : R) : Step 16 10 := .seqList [.alloc 13,.write 13 9 9,.write 13 1 i,
  .const 0 9,.write 13 0 9,.copy 13 9]

def meet (i j k l : R) : Step 16 10 := .seqList [.alloc 13,.write 13 9 9,.write 13 1 i,
  .write 13 2 j,.write 13 3 k,.write 13 4 l,.const 1 9,.write 13 0 9,.copy 13 9]

structure Emitted (f h : Rows 10) (s : Mem) (ms : List Marker) (x : SymX) (k : Rows 10)
    (t : Mem) : Prop where
  data : Data f k t ms
  inc : HeapSub h k
  col : column k (t.reg 9) x
  same : ∀ i : R, i ≠ 9 → i ≠ 13 → t.reg i = s.reg i

variable {f h : Rows 10} {s : Mem} {ms : List Marker} {a b c d : TaggedPoint} {i j k l : R}

theorem tag_mono {i a} (p : TaggedPointRow f i a) (inc : HeapSub f h) : TaggedPointRow h i a := by
  obtain ⟨r,lk,z⟩ := p;exact ⟨_,inc _ _ lk,z⟩

theorem single_runs (data : Data f h s ms) (p : point f (s.reg i) a) (hi : i ≠ 13) :
    ∃ u g, Run (lift ((single i).toRoutine 15)) s u 11 (s.size+1) ∧ Emitted f h s ms (.point a) g u := by
  let z := s.heap.keys.sup Nat.succ
  let r := Function.update (Function.update (Function.update (fun _ : Fin 10 => Word.nil) 9
    (s.reg 9)) 1 (s.reg i)) 0 (.scalar 0)
  let u : Mem := ⟨(((s.put 13 (.ptr z)).put 9 (.scalar 0)).put 9 (.ptr z)).reg,s.heap.insert z r⟩
  have ev : (single i).exec s = some u := by
    simp +decide [single,Step.seqList,Step.exec,u,r,z,Store.put,hi]
  have ptr : u.reg 9 = .ptr z := by simp [u,Store.put]
  obtain ⟨next,inc⟩ := data.alloc (r:=r) (fresh_notMem_heap _) (by simp [r]) rfl ptr
    (by simp +decide [u,Store.put])
  obtain ⟨v,e,pt⟩ := p
  exact ⟨u,_,bank (Step.sound _ _ ev).1,next,inc,⟨z,ptr,r,v,Finmap.lookup_insert _,
    by simp [r],by simp [r,e],tag_mono pt next.base⟩,by intro j x y;simp [u,Store.put,x,y]⟩

theorem meet_runs (data : Data f h s ms)
    (x : point f (s.reg i) a) (y : point f (s.reg j) b)
    (w : point f (s.reg k) c) (v : point f (s.reg l) d)
    (hi : i ≠ 13) (hj : j ≠ 13) (hk : k ≠ 13) (hl : l ≠ 13) :
    ∃ u g, Run (lift ((meet i j k l).toRoutine 15)) s u 17 (s.size+1) ∧
      Emitted f h s ms (.meet a b c d) g u := by
  let z := s.heap.keys.sup Nat.succ
  let r := Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (fun _ : Fin 10 => Word.nil) 9 (s.reg 9)) 1
      (s.reg i)) 2 (s.reg j)) 3 (s.reg k)) 4 (s.reg l)) 0 (.scalar 1)
  let u : Mem := ⟨(((s.put 13 (.ptr z)).put 9 (.scalar 1)).put 9 (.ptr z)).reg,s.heap.insert z r⟩
  have ev : (meet i j k l).exec s = some u := by
    simp +decide [meet,Step.seqList,Step.exec,u,r,z,Store.put,hi,hj,hk,hl]
  have ptr : u.reg 9 = .ptr z := by simp [u,Store.put]
  obtain ⟨next,inc⟩ := data.alloc (r:=r) (fresh_notMem_heap _) (by simp [r]) rfl ptr
    (by simp +decide [u,Store.put])
  obtain ⟨u₁,e₁,p₁⟩ := x
  obtain ⟨u₂,e₂,p₂⟩ := y
  obtain ⟨u₃,e₃,p₃⟩ := w
  obtain ⟨u₄,e₄,p₄⟩ := v
  exact ⟨u,_,bank (Step.sound _ _ ev).1,next,inc,⟨z,ptr,r,u₁,u₂,u₃,u₄,Finmap.lookup_insert _,
    by simp [r],by simp [r,e₁],by simp [r,e₂],by simp [r,e₃],by simp [r,e₄],
    tag_mono p₁ next.base,tag_mono p₂ next.base,tag_mono p₃ next.base,tag_mono p₄ next.base⟩,
    by intro j x y;simp [u,Store.put,x,y]⟩

def resolve (port : Ports) (i j : R) := branch port.prev 15 (lift ((single port.cur).toRoutine 15))
  (branch port.cur 15 (lift ((single port.prev).toRoutine 15))
    (lift ((meet i j port.prev port.cur).toRoutine 15)))

theorem resolve_runs (data : Data f h s ms) {port : Ports} {sl : Slider}
    (cfg : At f port s sl) (nil : s.reg 15 = .nil)
    (x : point f (s.reg i) a) (y : point f (s.reg j) b) (hi : i ≠ 13) (hj : j ≠ 13)
    (nonempty : sl.all ≠ []) :
    ∃ u g, Run (resolve port i j) s u 19 (s.size+1) ∧ Emitted f h s ms (answer a b sl) g u := by
  have high : port.prev.val ≤ 7 := port.hi
  have next := port.next
  have hk : port.prev ≠ 13 := by simp [Fin.ext_iff];omega
  have hl : port.cur ≠ 13 := by simp [Fin.ext_iff];omega
  rcases sl with ⟨_|⟨p,ps⟩,_|⟨q,qs⟩⟩
  · exact (nonempty rfl).elim
  · have e : s.reg port.prev = .nil := cfg.prev
    have pt : point f (s.reg port.cur) q := cfg.cur.head
    obtain ⟨u,g,run,o⟩ := single_runs data pt hl
    unfold resolve
    refine ⟨u,g,?_,o⟩
    apply Run.mono (cond (b:=true) (by simp [e,nil]) run) (by decide) (by omega)
  · have pt : point f (s.reg port.prev) p := cfg.prev
    have e : s.reg port.cur = .nil := cfg.cur.head
    obtain ⟨u,g,run,o⟩ := single_runs data pt hk
    obtain ⟨_,ptr,_⟩ := pt
    refine ⟨u,g,?_,o⟩
    unfold resolve
    apply Run.mono (cond (b:=false) (by simp [ptr,nil])
      (cond (b:=true) (by simp [e,nil]) run)) (by decide) (by omega)
  have pt : point f (s.reg port.prev) p := cfg.prev
  have qt : point f (s.reg port.cur) q := cfg.cur.head
  obtain ⟨u,g,run,o⟩ := meet_runs data x y pt qt hi hj hk hl
  obtain ⟨_,ptr,_⟩ := pt
  obtain ⟨_,cur,_⟩ := qt
  refine ⟨u,g,?_,o⟩
  unfold resolve
  apply Run.mono (cond (b:=false) (by simp [ptr,nil])
    (cond (b:=false) (by simp [cur,nil]) run)) (by decide) (by omega)

end Sweep
end DCH.Unified.Merger.MergerInit
