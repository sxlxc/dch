module
public import DCH.Unified.Merger.SpineCore.OwnerLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical


open DisjointCoreCreate (Bank)
variable {s : Pin.Machine} {x : Data} {base g h f : Heap} {r : ℕ}
  {tab : IncidentTable} {I : Inputs} {u : Name}

def startOwners : Pin.Op := .seqList [.copy 21 1,.clear 2,.const 0 3]
def finish : Pin.Program :=
  .seq 20 Pin.both (.seq 20 (startOwners.toRoutine 20) (Cross.loop.bank 19))

private theorem budget {a b n p : ℕ} (sub : a ≤ b) (cap : b ≤ 256*n) (pos : 1 ≤ n) :
    p*n + 1 + (5+1+(66*a+1)) ≤ (p+16904)*n := by
  rw [Nat.add_mul];omega

theorem finish_runs (live : LiveGraph x r base g tab) (l : Logical x I ∅ u)
    (m : Linked x r g h) (sp : Split s.heap h f) (cur : s.reg 9 = .ptr r) :
    ∃ t k, finish.Runs s t ((Pin.factor+16904)*volume I) s.size ∧ Split t.heap k f ∧
      SpineOverlay x g k ∧ k.lookup r = some (headerRow x) ∧
      t.reg 0 = s.reg 0 ∧ t.reg 9 = .ptr r := by
  obtain ⟨τ,cert,ready⟩ := (l.cert.and (Cross.model l)).exists
  obtain ⟨y,k,go,part,pins,p,q,hd⟩ := Pin.complete live l m sp cur
  let z := ((y.put 1 (ptr (spine x))).put 2 .nil).put 3 (.scalar 0)
  have ev : startOwners.exec y = some z := by
    simp +decide [startOwners,Step.seqList,Step.exec,hd,z,Store.put]
  have prep : (startOwners.toRoutine 20).Runs y z 5 y.size := (Step.sound _ _ ev).1
  obtain ⟨a,run,out,final,rep,top⟩ := Cross.loop_runs (s:=z.base (R:=16) (K:=19))
    live (ready _ cert) pins.toMask part pins.links (pre:=[]) (zs:=spine x) rfl rfl rfl rfl
  have call := Cross.loop.bank_runs (z.extra (R:=16) (K:=19)) run
  rw [Store.extend_base] at call
  let t := a.extend (z.extra (R:=16) (K:=19))
  have same (i : Fin 16) : t.reg (Fin.castAdd 19 i) = a.reg i := by
    change (t.base (R:=16) (K:=19)).reg _ = _
    rw [show t.base (R:=16) (K:=19) = a from Store.base_extend ..]
  have sub := m.unique.length_le_of_subset (List.map_subset SiteData.addr (spine_scan x).sub)
  simp only [List.length_map] at sub
  have cap := l.capacity
  unfold slots at cap
  obtain ⟨overlay,root⟩ := Cross.overlay live l m pins final
  exact ⟨t,_,(Routine.seq_runs 20 go (Routine.seq_runs 20 prep call)).mono
    (budget sub ((Nat.le_add_right ..).trans cap) (by unfold volume;omega))
    (max_le le_rfl (max_le go.output_size go.output_size)),out,overlay,root,
    (same 0).trans (rep.trans p),(same 9).trans (top.trans q)⟩

def initRate := 8477 + 1 + (Pin.factor+16904)
def initSpine : Routine R_core 10 :=
  .seq (DisjointCoreCreate.Bands.pin 8) linkRoutine (finish.bank spare)

private theorem limit {n p : ℕ} (pos : 1 ≤ n) :
    8477*n + 1 + (p+16904)*n ≤ (8477+1+(p+16904))*n := by
  rw [Nat.add_mul (8477+1)];omega

theorem initSpine_runs {s : Bank} (live : LiveGraph x r base g tab) (l : Logical x I ∅ u)
    (initial : x.presentation = none) (sp : Split s.heap g f) (cur : (small s).reg 9 = .ptr r) :
    ∃ t k, initSpine.Runs s t (initRate*volume I) s.size ∧ Split t.heap k f ∧
      SpineOverlay x g k ∧ k.lookup r = some (headerRow x) ∧
      (small t).reg 0 = (small s).reg 0 ∧ (small t).reg 9 = .ptr r := by
  obtain ⟨y,h,one,part,linked,p,q⟩ := link_runs live l initial sp cur
  obtain ⟨v,k,two,out,overlay,hdr,rep,top⟩ :=
    finish_runs (s:=y.base (R:=35) (K:=spare)) live l linked part q
  have call := finish.bank_runs (y.extra (R:=35) (K:=spare)) two
  rw [Store.extend_base] at call
  refine ⟨_,_,(Routine.seq_runs (DisjointCoreCreate.Bands.pin 8) one call).mono
    (limit (by unfold volume;omega)) (max_le le_rfl one.output_size),out,overlay,hdr,?_,?_⟩
  · change ((v.extend (y.extra (R:=35) (K:=spare))).base (R:=35) (K:=spare)).reg 0 = _
    rw [Store.base_extend];exact rep.trans p
  change ((v.extend (y.extra (R:=35) (K:=spare))).base (R:=35) (K:=spare)).reg 9 = _
  rw [Store.base_extend];exact top

end DCH.Unified.Merger.SpineCore.Init
