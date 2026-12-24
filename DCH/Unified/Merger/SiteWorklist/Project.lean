module

public import DCH.Unified.Merger.SiteWorklist.Frame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

open PerturbCmp SymbolicApply

/-- A vertical alignment uses the local edge of the outer chain, and
fingers to either side of the cut. The pivot's payload is a tagged point.
It links to two boundary descriptors, one for each orientation. -/
structure Projection where
  point : TaggedPoint
  edge : SymShortcut
  before : Word
  after : Word
  selected : Word
  inverted : Word

def Projection.bound (v : Projection) :=
  if strictlyAbove v.point v.edge then v.inverted else v.selected

def Projection.Stored (v : Projection) (h : Rows 10) (w : Word) :=
  ∃ i r, w = .ptr i ∧ h.lookup i = some r ∧ TaggedPointRow h i v.point ∧
    r 3 = v.before ∧ r 4 = v.after ∧ r 5 = v.selected ∧ r 6 = v.inverted ∧
    MergerReplace.Probe.Line h (r 7) v.edge ∧ r 9 = .ptr i

def prepare : Micro := .seqList [.copy 3 1,.read 3 7 4,.read 3 3 42,.read 3 4 43]
def choose : Micro := .ifEq 6 33 (.read 3 5 44) (.read 3 6 44)
def project : Machine := seq (embed (prepare.toRoutine 33))
  (seq ((Color.bit 4 6).bank 16) (embed (choose.toRoutine 33)))

def Stable (s t : State) := ∀ i : Fin 48, i ≠ 1 → i ≠ 4 → i ≠ 6 →
  i.val < 42 → t.reg i = s.reg i

structure Projected (s t : State) (v : Projection) : Prop where
  heap : t.heap = s.heap
  before : t.reg 42 = v.before
  after : t.reg 43 = v.after
  bound : t.reg 44 = v.bound
  keep : Stable s t

def projectCost := 7+1+(Color.clock+1+2)

theorem project_runs {s : Memory} {v : Projection} (nil : (view s).reg 33 = .nil)
    (data : v.Stored s.heap ((view s).reg 3)) :
    ∃ t, project.Runs s t projectCost s.size ∧ Projected (view s) (view t) v := by
  obtain ⟨i,r,ptr,lk,pt,b,a,sel,inv,⟨j,pr,nx,ln,edge⟩,self⟩ := data
  let u := ((((view s).put 1 (.ptr i)).put 4 (.ptr j)).put 42 v.before).put 43 v.after
  have ev : prepare.exec (view s) = some u := by
    simp +decide [prepare,Step.seqList,Step.exec,Store.put,u,ptr,show (view s).heap = s.heap by rfl,lk,ln,b,a]
  have run : (prepare.toRoutine 33).Runs (view s) u 7 s.size := (Step.sound _ _ ev).1
  obtain ⟨y,go,eq⟩ := embed_runs (s:=s) run
  let z := y.base (R:=Color.R) (K:=16)
  have cur : z.reg (Color.port 1) = .ptr i := by
    rw [show z.reg _ = _ from port_eq y 1,eq]; rfl
  have line : z.reg (Color.port 4) = .ptr j := by
    rw [show z.reg _ = _ from port_eq y 4,eq]; rfl
  have heap : z.heap = s.heap := congrArg Store.heap eq
  obtain ⟨q,call,hq,out,k⟩ := Color.bit_runs z 4 6 (p:=v.point) (sc:=v.edge) cur
    (by rw [heap];exact ⟨r,lk,self⟩) (heap.symm ▸ pt) ⟨j,pr,nx,line,heap.symm ▸ edge⟩
  obtain ⟨m,mid,lo,hi⟩ := call_runs (s:=y) call
  have keep (l : Fin 48) (ne : l ≠ 6) : (view m).reg l = u.reg l := by
    rw [←eq]
    by_cases e : 32 ≤ l.val
    · exact hi l e
    let d : Fin 32 := ⟨l.val,by omega⟩
    have h : l = Fin.castAdd 16 d := rfl
    rw [h]
    change (low (view m)).reg d = (low (view y)).reg d
    rw [lo,←port_eq]
    exact k d (fun a => ne (congrArg (Fin.castAdd 16) a))
  have hm : (view m).heap = s.heap := (congrArg Store.heap lo).trans (hq.trans heap)
  have bt : (view m).reg 6 = Splitter.bitWord (strictlyAbove v.point v.edge) :=
    (congrArg (fun b : Splitter.Mem => b.reg 6) lo).trans out
  let t := (view m).put 44 v.bound
  have pick : choose.exec (view m) = some t := by
    cases e : strictlyAbove v.point v.edge <;>
      simp +decide [choose,Step.exec,t,bt,keep 33 (by decide),keep 3 (by decide),u,
        Store.put,nil,ptr,hm,lk,sel,inv,Projection.bound,e,Splitter.bitWord]
  have final : (choose.toRoutine 33).Runs (view m) t 2 (view m).size := (Step.sound _ _ pick).1
  obtain ⟨w,last,hw⟩ := embed_runs (s:=m) final
  have sz : z.size = s.size := congrArg (fun g : Rows 10 => g.keys.card) heap
  have sz' : (view m).size = s.size := congrArg (fun g : Rows 10 => g.keys.card) hm
  refine ⟨w,(Routine.seq_runs (bank 33) go (Routine.seq_runs (bank 33) mid last)).mono
    le_rfl (by omega),?_⟩
  rw [hw]
  refine ⟨hm,?_,?_,by simp [t,Store.put],?_⟩
  · simp +decide [t,Store.put,keep 42 (by decide),u]
  · simp +decide [t,Store.put,keep 43 (by decide),u]
  intro l x y z le
  simp [t,Store.put,Function.update_of_ne (show l ≠ 44 by omega),keep l z,u,x,y,
    Function.update_of_ne (show l ≠ 42 by omega),Function.update_of_ne (show l ≠ 43 by omega)]

end DCH.Unified.Merger.SiteWorklist
