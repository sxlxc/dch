module

public import DCH.Unified.Merger.SiteWorklist.Transfer
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Stage
open Fusion Active

def stash : Op := .seq (.copy (localReg 32) (parked 0)) (.clear (localReg 32))
def transfer := chain ((embed Harvest.routine).bank 2) (chain (stash.toRoutine (localReg 33)) attach)

variable {s : Memory} {g f base : Rows 10} {v : Word} {a xs packets : List Site}

private theorem apart' (i : Fin 2) (j : Fin Regs) : Fin.natAdd Regs i ≠ Fin.castAdd 2 j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem stash_runs : (stash.toRoutine (localReg 33)).Runs
    (s.extend ![.nil,v]) ((s.put (bank 32) .nil).extend ![(view s).reg 32,v]) 3 s.size := by
  apply (Step.sound _ _ ?_).1
  simp [stash,Step.exec,Store.put,Store.extend,parked,localReg]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Ne.symm (apart' _ _),Function.update_apply]
  fin_cases j <;> simp [apart',view,RegisterMap.gather]

def transferFee (pieces packets : ℕ) := Harvest.price pieces+1+(3+1+attachFee packets)

theorem transfer_runs (trees : WorklistRep base v packets g)
    (out : WorklistRep g ((view s).reg 34) a.reverse s.heap)
    (ok : ∀ x ∈ a, Harvest.Usable g x)
    (len : packets.length = (Harvest.fused g a).length) :
    ∃ (t : Memory) (w : Word) (k : Rows 10) (front jobs : List Site),
      transfer.Runs (s.extend ![.nil,v]) (t.extend ![w,v])
        (transferFee a.length packets.length) (s.size+a.length) ∧
      List.Forall₂ Harvest.Rel (Harvest.solids a) front ∧
      WorklistRep base w front k ∧ Packet.Attached packets (Harvest.fused g a) jobs ∧
      WorklistRep k ((view t).reg 32) jobs.reverse t.heap := by
  obtain ⟨u,front,h,run,rel,ar,link⟩ := Harvest.routine_runs out ok
  obtain ⟨m,go,eq⟩ := embed_runs (s:=s) run
  subst u
  obtain ⟨k,arch,pool⟩ := trees.swap ar
  let y := m.put (bank 32) .nil
  have empty : (view y).reg 32 = .nil := by simp [y,view,RegisterMap.gather,Store.put]
  have saved : (view y).reg 34 = (view m).reg 34 := by
    simp +decide [y,view,RegisterMap.gather,Store.put]
  rw [←saved] at link
  obtain ⟨t,jobs,fin,batch,post⟩ := attach_runs (s:=y) (w:=(view m).reg 32) pool link empty len
  have sz : m.size ≤ s.size+a.length := go.output_size
  have sz' : y.size = m.size := rfl
  have sz₀ : (view s).size = s.size := rfl
  exact ⟨t,_,k,front,jobs,(Routine.seq_runs (localReg 33) (Routine.bank_runs _ ![.nil,v] go)
    (Routine.seq_runs (localReg 33) stash_runs fin)).mono le_rfl (by omega),rel,arch,batch,post⟩

theorem emitted_bound {S T : Finset Point} {H : Finset Shortcut} {read : Decoder S T H}
    {bill : ℕ} {r w : Word} {h z : Rows 10}
    (rep : WorklistRep base r xs h) (tr : History read base xs f a bill)
    (out : WorklistRep f w a.reverse z)
    (le : z.keys.card ≤ h.keys.card+C_wl_sp*(1+mass xs)) :
    a.length ≤ (physSplitter.C+1+C_wl_sp)*(1+mass xs) := by
  have sz := rep.space
  have n := Harvest.count out
  rw [List.length_reverse] at n
  have sub : base.keys ⊆ f.keys := by
    intro i m
    obtain ⟨row,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
    exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (tr.ownership.1 _ _ lk))
  have := Finset.card_le_card sub
  rw [Nat.add_mul,Nat.mul_add (physSplitter.C+1) 1];omega

end Stage

end DCH.Unified.Merger.SiteWorklist
