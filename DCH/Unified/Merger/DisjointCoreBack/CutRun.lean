module
public import DCH.Unified.Merger.DisjointCoreBack.CutMark
public import DCH.Unified.Merger.GuardWindowBridge.Ports
public import DCH.Unified.Merger.DisjointCoreBack.CutReturn
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open DisjointCoreCreate InitLane SymbolicCreate
namespace Slab

def port := Banks.right CreateRegs 16 0
def paintedCuts := Banks.feed make paint port (Banks.right 16 16 1)
def run (j : Fin 10) := Banks.feed paintedCuts (hook j) (Fin.castAdd 32 port) 0

def colors (vs : List Loc) := (Banks.store (start vs) (start vs) ∅).reg
def inputs (vs : List Loc) (d : Fin CreateRegs → Word) (e : Hook) :=
  (Banks.store (Banks.store (Banks.store d (start vs) ∅).reg (colors vs) ∅).reg e.regs ∅).reg

def clock (w : Renew.Window) (n : ℕ) := work w n + 3 + (42*n+5) + 3 + (5*n+16)

structure Published (old : List ℕ) (vs : List Loc) (w : Renew.Window) (j : Fin 10) (e : Hook)
    (f g : Heap) : Prop where
  parts : ∃ b cs ws, b.Disjoint f ∧ Cuts.Tape b (Mark.frontCut cs) cs ∧
    cs.map Cut.symbolic = w.result.2 ∧ (∀ c ∈ cs, Cuts.OnLane vs c) ∧
    Mark.Trace false vs cs ws ∧
    g = e.result j cs (Mark.applyWrites (b ∪ clearRetired f old vs) ws)

variable {vs : List Loc} {w : Renew.Window} {d : Fin CreateRegs → Word} {f h : Heap}
  {e : Hook} {old : List ℕ}

theorem run_runs (j : Fin 10) (a : Renew.Ready ⟨d,h⟩ w (clearRetired f old vs))
    (src : Source vs w (clearRetired f old vs))
    (root : e.root ∈ f.keys) (pre : Live f e.pre) (post : Live f e.post) :
    ∃ t, (run j).Runs ⟨inputs vs d e,h⟩ t (clock w vs.length)
      (h.keys.card+2*w.size+2*vs.length) ∧ Published old vs w j e f t.heap := by
  obtain ⟨y,go,copy⟩ := make_runs a src
  obtain ⟨b,cs,sp,tape,sym,own⟩ := copy.rows
  have head : y.reg port = Mark.frontCut cs := Cuts.head_of tape.links
  have links := Cuts.build_links tape.links tape.rows
  have sub : HeapSub (clearRetired f old vs) y.heap := by rw [sp.eq];exact fun _ _ => TieBookWrapper.rightRead sp.sep
  have rows : Mark.track y.heap cs := by
    exact Mark.track_of (links.move (fun c m => by
      rw [sp.eq,Finmap.lookup_union_left]
      exact Finmap.mem_keys.mp (tape.keys.symm ▸ List.mem_toFinset.mpr ((Cut.addr_sub _).subset (List.mem_map_of_mem m)))))
  obtain ⟨ws,tr⟩ := trace src own sym
  have lane := Mark.path_of (Cuts.path_mono src.lane sub)
  have tags : Mark.Tags y.heap vs cs := by
    constructor
    · have path := Cuts.path_mono src.lane sub
      intro v m
      obtain ⟨xs,ys,eq⟩ := List.append_of_mem m
      rw [eq] at path
      exact (Cuts.drop_path path).2.1
    intro c m
    rw [sp.eq]
    exact ⟨Cut.tagged (TieBookWrapper.leftRead (tape.points c m).1),
      Cut.tagged (TieBookWrapper.leftRead (tape.points c m).2)⟩
  obtain ⟨v,two,hp⟩ := paint_runs lane rows tags tr
  have changeColor : (⟨colors vs,y.heap⟩ : Store 32 10).put (Banks.right 16 16 1) (y.reg port) =
      ⟨colorArgs vs (Mark.frontCut cs),y.heap⟩ := by
    rw [head,Store.put,colors,GuardWindowBridge.Ports.right];rfl
  rw [← changeColor] at two
  have first_ := Banks.feed_runs port (Banks.right 16 16 1) go two
  have dom : v.heap.keys = y.heap.keys := by rw [hp,Mark.sameKeys]
  have inc : f.keys ⊆ v.heap.keys := by rw [dom,sp.eq,Finmap.keys_union,clear_keys];exact Finset.subset_union_right
  have track : Mark.track v.heap cs := by rw [hp];exact Mark.track_after _ rows
  obtain ⟨t,last,out⟩ := hook_runs (e:=e) j track (inc root) (fun i m => inc (pre i m))
    (fun i m => inc (post i m))
  have pos : (Banks.store y.reg v.reg v.heap).reg (Fin.castAdd 32 port) = Mark.frontCut cs :=
    (Banks.left_reg ..).trans head
  rw [← pos] at last
  have result := Banks.feed_runs (b:=e.regs) (Fin.castAdd 32 port) 0 first_ last
  have sy : y.size ≤ h.keys.card+2*w.size+2*vs.length := go.output_size
  have sv : v.size ≤ y.size := two.output_size
  change Cuts.Tape b (y.reg port) cs at tape
  rw [head] at tape
  have le := Cuts.limit src.order
  rw [← sym,List.length_map] at le
  refine ⟨_,result.mono (by unfold clock;omega) ?_,b,cs,ws,?_,tape,sym,own,tr,?_⟩
  · change max (max (h.keys.card+2*w.size+2*vs.length) (max y.size y.size)) (max v.size v.size) ≤ _
    omega
  · exact fun i m n => sp.sep i m (by rwa [← Finmap.mem_keys,clear_keys,Finmap.mem_keys])
  change t.heap = _
  rw [out,hp,sp.eq]

end Slab

end DCH.Unified.Merger.DisjointCoreBack
