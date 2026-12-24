module

public import DCH.Unified.Merger.CertRefine.Create
public import DCH.Unified.Merger.SymbolicApply
public import DCH.Unified.Merger.SymbolicCreate
public import DCH.Unified.Merger.SymbolicBridgeSearch
public import DCH.Unified.Merger.Splitter.ProbePair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine
open PointerMachine HeapFrame PerturbCmp SymbolicApply Filter
open FingerTree24Mut (Step Item ItemStored)
open scoped Classical

def itemFor (item cache : ℕ) (p : Point) : Item := ⟨item,p.1,.ptr cache⟩

theorem point_compatible {h : Rows 10} {a : ℕ} {p : Point} {tag : Tag}
    (rd : h.lookup a = some (pointRow p tag)) :
    TaggedPointRow h a ⟨p,tag⟩ ∧ SymbolicCreate.TaggedPointRow h a ⟨p,tag⟩ ∧
    SymbolicBridgeSearch.TaggedPointRow h a ⟨p,tag⟩ := by
  have one : TaggedPointRow h a ⟨p,tag⟩ :=
    ⟨_,rd,by simp [pointRow],by simp [pointRow],by simp [pointRow]⟩
  exact ⟨one,one,one⟩

theorem payload_compatible {h : Rows 10} {a i parent : ℕ} {p : Point}
    (stored : ItemStored h parent (itemFor i a p)) :
    Splitter.Points h (.ptr i) (.ptr a) := by
  obtain ⟨row,l,_,_,_,_,_,_,_,pay⟩ := stored
  exact ⟨row,l,pay⟩

namespace Color
abbrev R := 32 + MarkRegs
abbrev State := Store R 10
def port (i : Fin 32) : Fin R := Fin.castAdd MarkRegs i
def bank : Fin MarkRegs ↪ Fin R :=
  ⟨Fin.natAdd 32,fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

private theorem apart (i : Fin 32) (j : Fin MarkRegs) : port i ≠ bank j := by
  intro h
  have e := congrArg Fin.val h
  change i.val = 32 + j.val at e
  omega

private theorem diff {i j : Fin 11} (h : i ≠ j) : bank (markReg i) ≠ bank (markReg j) := by
  intro e
  exact h (Fin.ext (by simpa [markReg] using congrArg Fin.val (bank.injective e)))

def prep (c : Fin 32) : Step R 10 :=
  .seqList [.read (port 1) 9 (bank patchCurReg),.copy (port c) (bank cand0Reg),
    .const 1 (bank oneReg),.clear (bank winnerReg),.clear (bank nilReg)]

def finish (dst : Fin 32) : Step R 10 :=
  .ifEq (bank winnerReg) (bank nilReg) (.clear (port dst)) (.const 1 (port dst))

def bit (c dst : Fin 32) : Routine R 10 :=
  .seq (port 0) ((prep c).toRoutine (port 0)) <|
  .seq (port 0) (RegisterMap.program (testCandBody cand0Reg) bank) ((finish dst).toRoutine (port 0))

def clock := 38 + predClock polyOrient

def Stored (s : State) (c : Fin 32) (sc : SymShortcut) :=
  ∃ a prev next, s.reg (port c) = .ptr a ∧ ShortcutRow s.heap a sc prev next

theorem bit_runs (s : State) (c dst : Fin 32) {item cache : ℕ} {p : TaggedPoint}
    {sc : SymShortcut} (cur : s.reg (port 1) = .ptr item)
    (payload : Splitter.Points s.heap (.ptr item) (.ptr cache))
    (pt : TaggedPointRow s.heap cache p) (cand : Stored s c sc) :
    ∃ t, (bit c dst).Runs s t clock s.size ∧ t.heap = s.heap ∧
      t.reg (port dst) = Splitter.bitWord (strictlyAbove p sc) ∧
      ∀ j, j ≠ dst → t.reg (port j) = s.reg (port j) := by
  obtain ⟨a,pr,nx,hc,hs⟩ := cand
  obtain ⟨r,rd,pay⟩ := payload
  change r 9 = .ptr cache at pay
  let u := ((((s.put (bank patchCurReg) (.ptr cache)).put (bank cand0Reg) (.ptr a)).put
    (bank oneReg) (.scalar 1)).put (bank winnerReg) .nil).put (bank nilReg) .nil
  have ev : (prep c).exec s = some u := by
    simp [prep,Step.seqList,Step.exec,u,Store.put,cur,rd,pay,apart,hc]
  have start : ((prep c).toRoutine (port 0)).Runs s u 9 s.size := (Step.sound _ _ ev).1
  let v := RegisterMap.gather bank u
  have cp : v.reg cand0Reg = .ptr a := by
    simp [v,RegisterMap.gather,u,Store.put,cand0Reg,nilReg,oneReg,winnerReg,
      diff (by decide : (1 : Fin 11) ≠ 6),diff (by decide : (1 : Fin 11) ≠ 5),
      diff (by decide : (1 : Fin 11) ≠ 7)]
  have pp : v.reg patchCurReg = .ptr cache := by
    simp [v,RegisterMap.gather,u,Store.put,patchCurReg,cand0Reg,nilReg,oneReg,winnerReg,
      diff (by decide : (0 : Fin 11) ≠ 6),diff (by decide : (0 : Fin 11) ≠ 5),
      diff (by decide : (0 : Fin 11) ≠ 7),diff (by decide : (0 : Fin 11) ≠ 1)]
  have one : v.reg oneReg = .scalar 1 := by
    simp [v,RegisterMap.gather,u,Store.put,nilReg,oneReg,winnerReg,
      diff (by decide : (7 : Fin 11) ≠ 6),diff (by decide : (7 : Fin 11) ≠ 5)]
  have win : v.reg winnerReg = .nil := by
    simp [v,RegisterMap.gather,u,Store.put,nilReg,winnerReg,diff (by decide : (5 : Fin 11) ≠ 6)]
  have nil : v.reg nilReg = .nil := by simp [v,RegisterMap.gather,u,Store.put]
  obtain ⟨w,go,heap,out,keep⟩ := testCandBody_runs cand0Reg
    (by simp [cand0Reg,markReg]) (by simp [cand0Reg,markReg]) v a cache sc p cp pp one
    ⟨pr,nx,hs⟩ pt
  have call := RegisterMap.runs _ bank u.reg go
  unfold v at call
  rw [RegisterMap.store_gather] at call
  let z := RegisterMap.store bank u.reg w
  have zw : z.reg (bank winnerReg) = (if strictlyAbove p sc then .ptr a else .nil) := by
    simp [z,RegisterMap.store,out,win]
  have zn : z.reg (bank nilReg) = .nil := by
    simp only [z,RegisterMap.store,RegisterMap.inside]
    exact (keep 6 (by decide) (by decide) (by decide)).trans nil
  let t := z.put (port dst) (Splitter.bitWord (strictlyAbove p sc))
  have done_ : ((finish dst).toRoutine (port 0)).Runs z t 2 z.size := by
    refine (Step.sound _ _ ?_).1
    cases h : strictlyAbove p sc <;> simp [finish,Step.exec,t,zw,zn,h,Splitter.bitWord]
  have size : z.size = s.size := congrArg (fun h : Rows 10 => h.keys.card) heap
  have size' : (RegisterMap.gather bank u).size = s.size := rfl
  refine ⟨t,(Routine.seq_runs (port 0) start (Routine.seq_runs (port 0) call done_)).mono
    (by unfold clock; omega) (by rw [size,size']; simp),heap,by simp [t,Store.put],?_⟩
  intro j hj
  have ne : port j ≠ port dst := by simpa [port] using hj
  simp only [t,Store.put,Function.update_of_ne ne,z,RegisterMap.store,
    RegisterMap.outside bank u.reg w.reg (fun i => (apart j i).symm)]
  simp [u,Store.put,apart]
end Color

open Color (port)

/-- Two independent oriented supporting lines. Ports 1,2,3 match the probe
item and color bits. Ports 4 and 5 hold the two line descriptors. -/
def colorOracleRoutine : Routine Color.R 10 :=
  .seq (port 0) (Color.bit 4 2) (Color.bit 5 3)

theorem colorOracleRoutine_runs (s : Color.State) {item cache : ℕ} {p : TaggedPoint}
    {red blue : SymShortcut} (cur : s.reg (port 1) = .ptr item)
    (payload : Splitter.Points s.heap (.ptr item) (.ptr cache))
    (pt : TaggedPointRow s.heap cache p) (r : Color.Stored s 4 red) (b : Color.Stored s 5 blue) :
    ∃ t, colorOracleRoutine.Runs s t (2 * Color.clock + 1) s.size ∧ t.heap = s.heap ∧
      t.reg (port 2) = Splitter.bitWord (strictlyAbove p red) ∧
      t.reg (port 3) = Splitter.bitWord (strictlyAbove p blue) ∧
      ∀ j : Fin 32, j ≠ 2 → j ≠ 3 → t.reg (port j) = s.reg (port j) := by
  obtain ⟨u,go,heap,left,pres⟩ := Color.bit_runs s 4 2 cur payload pt r
  have bu : Color.Stored u 5 blue := by
    unfold Color.Stored; rw [heap,pres 5 (by decide)]; exact b
  obtain ⟨t,run,eq,right,save⟩ := Color.bit_runs u 5 3 ((pres 1 (by decide)).trans cur)
    (heap.symm ▸ payload) (heap.symm ▸ pt) bu
  have size : u.size = s.size := by rw [Store.size,heap]; rfl
  exact ⟨t,(Routine.seq_runs (port 0) go run).mono (by omega) (by omega),eq.trans heap,
    (save 2 (by decide)).trans left,right,fun j h k => (save j k).trans (pres j h)⟩

end DCH.Unified.Merger.CertRefine
