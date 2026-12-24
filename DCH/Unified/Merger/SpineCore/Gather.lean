module
public import DCH.Unified.Merger.SpineCore.Slab
public import DCH.Unified.Merger.DisjointCoreWindow.ArchiveTrim
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open DisjointCoreWindow ArchivePath
open FingerTree24Mut (Step)
namespace Extract

abbrev Slot := Fin 24
def dst (j : Slot) : Port := ⟨32+j.val,by omega⟩
def west (j : Slot) : Port := ⟨56+j.val,by omega⟩
def east (j : Slot) : Port := ⟨80+j.val,by omega⟩
abbrev Triple := Word × Word × Word
def blank : Triple := (.nil,.nil,.nil)
def readSlot (s : State) (j : Slot) : Triple := (s.reg (dst j),s.reg (west j),s.reg (east j))
def snapshot (h : Heap) (i : ℕ) : Triple :=
  let row := (h.lookup i).getD (fun _ => .nil)
  (.ptr i,row 0,row 1)

def capture (j : Slot) : Step 124 10 :=
  .ifEq 5 6 (.seqList [.clear (dst j),.clear (west j),.clear (east j)])
    (.seqList [.copy 5 (dst j),.read 5 0 (west j),.read 5 1 (east j),.read 5 8 5])

def gather : List Slot → Step 124 10
  | [] => .skip
  | j::js => .seq (capture j) (gather js)

structure Frame (s t : State) (js : List Slot) : Prop where
  heap : t.heap = s.heap
  low : ∀ k : Port, k.val < 32 → k ≠ 5 → t.reg k = s.reg k
  other : ∀ k ∉ js, readSlot t k = readSlot s k

variable {s t v : State} {j : Slot} {js : List Slot} {i : ℕ} {r : Row}

def put (s : State) (j : Slot) (v : Triple) (w : Word) :=
  (((s.put (dst j) v.1).put (west j) v.2.1).put (east j) v.2.2).put 5 w

theorem put_spec (s : State) (j : Slot) (v : Triple) (w : Word) :
    Frame s (put s j v w) [j] ∧ readSlot (put s j v w) j = v ∧
      (put s j v w).reg 5 = w := by
  refine ⟨⟨rfl,?_,?_⟩,?_,rfl⟩
  · intro k hk ne
    simp [put,Store.put,ne,show k ≠ dst j by simp only [Ne,Fin.ext_iff,dst];omega,
      show k ≠ west j by simp only [Ne,Fin.ext_iff,west];omega,show k ≠ east j by simp only [Ne,Fin.ext_iff,east];omega]
  · intro k m
    have diff : k ≠ j := by simpa using m
    have dis : ∀ a b : Slot, a ≠ b →
        ∀ i ∈ [dst a,west a,east a], i ≠ 5 ∧ i ≠ dst b ∧ i ≠ west b ∧ i ≠ east b := by
      intro a b h i m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl <;> simp only [Ne,Fin.ext_iff,dst,west,east] at * <;> omega
    obtain ⟨a,b,c,d⟩ := dis k j diff (dst k) (by simp)
    obtain ⟨e,f,g,h⟩ := dis k j diff (west k) (by simp)
    obtain ⟨p,q,r,t⟩ := dis k j diff (east k) (by simp)
    simp [readSlot,put,Store.put,a,b,c,d,e,f,g,h,p,q,r,t]
  have sep : ∀ a : Slot, dst a ≠ 5 ∧ dst a ≠ east a ∧ dst a ≠ west a ∧
      west a ≠ 5 ∧ west a ≠ east a ∧ east a ≠ 5 := by decide
  obtain ⟨a,b,c,d,e,f⟩ := sep j
  simp [readSlot,put,Store.put,a,b,c,d,e,f]

theorem empty_step (eq : s.reg 5 = s.reg 6) :
    (capture j).exec s = some (put s j blank (s.reg 6)) := by
  simp only [capture,Step.exec,eq,↓reduceIte]
  simp [put,blank,Step.seqList,Step.exec,Store.put]
  have sep : ∀ a : Slot, (5 : Port) ≠ dst a ∧ (5 : Port) ≠ west a ∧ (5 : Port) ≠ east a := by decide
  obtain ⟨a,b,c⟩ := sep j
  simp [a,b,c,eq]

theorem full_step (cur : s.reg 5 = .ptr i) (ne : s.reg 5 ≠ s.reg 6)
    (lk : s.heap.lookup i = some r) :
    (capture j).exec s = some (put s j (.ptr i,r 0,r 1) (r 8)) := by
  simp only [capture,Step.exec,ne,↓reduceIte]
  simp [Step.seqList,Step.exec,put,Store.put,cur,lk,show (5 : Port) ≠ dst j by simp only [Ne,Fin.ext_iff,dst];omega,
    show (5 : Port) ≠ west j by simp only [Ne,Fin.ext_iff,west];omega,show (5 : Port) ≠ east j by simp only [Ne,Fin.ext_iff,east];omega]

theorem Frame.cons (a : Frame s t [j]) (b : Frame t v js) : Frame s v (j::js) :=
  ⟨b.heap.trans a.heap,fun k h ne => (b.low k h ne).trans (a.low k h ne),fun k m =>
    (b.other k (fun n => m (.tail _ n))).trans (a.other k
      (fun n => m (List.mem_cons.mpr (.inl (List.mem_singleton.mp n)))))⟩

end Extract

end DCH.Unified.Merger.SpineCore
