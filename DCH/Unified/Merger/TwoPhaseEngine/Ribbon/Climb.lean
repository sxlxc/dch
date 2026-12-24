module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Arrow
public import DCH.Unified.Merger.TwoPhaseEngine.WingStep
import Mathlib.Tactic

/-! A cache step jumps to the farStep marked locator unless the current locator is already there. Only a run's extreme marks are read. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Ribbon
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay DisjointCoreCreate.Anchors Set
open TieBookWrapper (Heap)
open ColumnRay Wing
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {x : Data} {sd : Bool} {f : Heap} {τ : Params} {S T : Finset Point} {H : Finset Shortcut}
  {a b c d : Loc} {k j : Cut}

open FingerTree24Mut
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
variable {back : Bool} {cert : PointCertificate S T H} {j₀ : ColumnRay.Shot}
  {P Q : Point} {s t : State} {r r' : Fin 32}

open DisjointCoreCreate.Bridge (Consecutive)
variable {u v w m n : Loc} {R : State → Prop}

open SymbolicApply
open TieBookWrapper (Row)
variable {h : Heap} {east : Bool} {row : Row} {i : ℕ}

def DirectHop (h : Heap) (east : Bool) (row : Row) (b : Loc) :=
  ∃ j r, row (Wing.link east) = .ptr j ∧ h.lookup j = some r ∧ r 2 = .ptr b.cache

def Remote (h : Heap) (east : Bool) (i p : ℕ) :=
  ∃ cut c rc j rj n rn, h.lookup i = some cut ∧ cut (target east) = .ptr c ∧
    h.lookup c = some rc ∧ rc 6 = .ptr j ∧ h.lookup j = some rj ∧
    rj (Wing.link (!east)) = .ptr n ∧ h.lookup n = some rn ∧ rn 2 = .ptr p

def Climb (h : Heap) (east : Bool) (a b : Loc) :=
  ∃ ca ra, h.lookup a.cache = some ca ∧ ca 6 = .ptr a.addr ∧ h.lookup a.addr = some ra ∧
    ((ra 7 = .nil ∧ DirectHop h east ra b) ∨
      ∃ i p, ra 7 = .ptr i ∧ Remote h east i p ∧
        ((p = a.cache ∧ DirectHop h east ra b) ∨ (p ≠ a.cache ∧ p = b.cache)))

def farStep (east : Bool) : Step R_tp 10 := .seqList [
  .read (port 2) (target east) (port 2),.read (port 2) 6 (port 2),
  .read (port 2) (Wing.link (!east)) (port 2),.read (port 2) 2 (port 2)]

def prefixStep : Step R_tp 10 := .seqList [
  .copy (high 12) (high 13),.read (high 12) 6 (port 1),.read (port 1) 7 (port 2)]

def orientStep (east : Bool) : Step R_tp 10 :=
  .ifEq (port 2) (high 15) (.copy (high 12) (port 2)) (farStep east)

def closeStep (east : Bool) : Step R_tp 10 :=
  .ifEq (port 2) (high 12)
    (.seq (.read (port 1) (Wing.link east) (port 1)) (.read (port 1) 2 (high 12)))
    (.seq (.copy (port 1) (port 1)) (.copy (port 2) (high 12)))

def climb (east : Bool) : Step R_tp 10 := .seq prefixStep (.seq (orientStep east) (closeStep east))

theorem Remote.exec {p : ℕ} (jump : Remote h east i p) (start : s.reg (port 2) = .ptr i)
    (sub : CertRefine.Seed.Contains h s.heap) :
    (farStep east).exec s = some (s.put (port 2) (.ptr p)) := by
  obtain ⟨_,_,_,_,_,_,_,rd,target',c,addr',r,ln,u,final⟩ := jump
  simp [farStep,Step.exec,Step.seqList,Store.put,start,sub _ _ rd,target',sub _ _ c,addr',
    sub _ _ r,ln,sub _ _ u,final]

theorem climb_runs (read : Climb h east a b) (cur : At s w a)
    (sub : CertRefine.Seed.Contains h s.heap) :
    ∃ t, ((climb east).toRoutine (port 27)).Runs s t 19 s.size ∧ t.heap = s.heap ∧
      At t w b ∧ bankRegs t 13 = .ptr a.cache ∧
      ∀ j : Fin 32, j ≠ 12 → j ≠ 13 → bankRegs t j = bankRegs s j := by
  obtain ⟨ca,ra,ha,addr,loc,route⟩ := read
  obtain ⟨ptr,nil,args⟩ := cur
  change s.reg (high 12) = _ at ptr
  change s.reg (high 15) = _ at nil
  let init := ((s.put (high 13) (.ptr a.cache)).put (port 1) (.ptr a.addr)).put (port 2) (ra 7)
  let mid (p : ℕ) := init.put (port 2) (.ptr p)
  let out (last p : ℕ) := ((mid p).put (port 1) (.ptr last)).put (high 12) (.ptr b.cache)
  have ini : prefixStep.exec s = some init := by
    simp [prefixStep,Step.seqList,Step.exec,Store.put,init,ptr,sub _ _ ha,addr,sub _ _ loc,
      Exact.high_ne (show (12 : Fin 32) ≠ 13 by decide)]
  have ptr' : init.reg (high 12) = .ptr a.cache := by
    simp [init,Store.put,Exact.high_ne (show (12 : Fin 32) ≠ 13 by decide),
      show high 12 ≠ port 1 from apart _ _,show high 12 ≠ port 2 from apart _ _,ptr]
  have z : init.reg (high 15) = .nil := by
    simp [init,Store.put,Exact.high_ne (show (15 : Fin 32) ≠ 13 by decide),
      show high 15 ≠ port 1 from apart _ _,show high 15 ≠ port 2 from apart _ _,nil]
  have mark : init.reg (port 2) = ra 7 := by simp [init,Store.put]
  have key (p) : (mid p).reg (high 12) = .ptr a.cache := by
    simp [mid,Store.put,show high 12 ≠ port 2 from apart _ _,ptr']
  have pos (p) : (mid p).reg (port 1) = .ptr a.addr := by
    simp [mid,init,Store.put,Fusion.ports (show (1 : Fin 32) ≠ 2 by decide)]
  have val (p) : (mid p).reg (port 2) = .ptr p := by simp [mid,Store.put]
  have ex : ∃ last p, (climb east).exec s = some (out last p) := by
    obtain ⟨p,mov,dir⟩ : ∃ p, (orientStep east).exec init = some (mid p) ∧
        ((p = a.cache ∧ DirectHop h east ra b) ∨ (p ≠ a.cache ∧ p = b.cache)) := by
      rcases route with ⟨none_,j⟩|⟨i,p,hit,jump,dir⟩
      · exact ⟨a.cache,by simp [orientStep,Step.exec,mark,none_,z,ptr',mid],.inl ⟨rfl,j⟩⟩
      refine ⟨p,?_,dir⟩
      rw [orientStep,Step.exec,ite_eq_right (by simp [mark,hit,z])]
      exact jump.exec (mark.trans hit) sub
    have close : ∃ last, (closeStep east).exec (mid p) = some (out last p) := by
      rcases dir with ⟨eq,j,r,ln,rb,cb⟩|⟨ne,eq⟩
      · have h := sub _ _ loc
        have h' := sub _ _ rb
        change (mid p).heap.lookup _ = _ at h h'
        refine ⟨j,?_⟩
        subst p
        simp [closeStep,Step.exec,val,key,pos,h,ln,h',cb,out,Store.put]
      subst p
      exact ⟨a.addr,by simp [closeStep,Step.exec,val,key,ne,pos,out,Store.put,
        Fusion.ports (show (2 : Fin 32) ≠ 1 by decide)]⟩
    obtain ⟨last,clk⟩ := close
    exact ⟨last,p,by simp only [climb,Step.exec,ini,Option.bind_some,mov,clk]⟩
  obtain ⟨last,p,exec⟩ := ex
  have keep (j : Fin 32) (l : j ≠ 12) (r : j ≠ 13) : bankRegs (out last p) j = bankRegs s j := by
    change (out last p).reg (high j) = _
    simp [out,mid,init,Store.put,Exact.high_ne l,Exact.high_ne r,show high j ≠ port 1 from apart _ _,
      show high j ≠ port 2 from apart _ _];rfl
  refine ⟨out last p,(Step.sound _ _ exec).1,rfl,⟨Function.update_self ..,
    (keep 15 (by decide) (by decide)).trans nil,?_⟩,?_,keep⟩
  · simp (disch := decide) only [Exact.Query.loaded,keep];exact args
  change (out last p).reg (high 13) = _
  simp [out,mid,init,Store.put,Exact.high_ne (show (13 : Fin 32) ≠ 12 by decide),
    show high 13 ≠ port 1 from apart _ _,show high 13 ≠ port 2 from apart _ _]

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
