module

public import DCH.Hull.ChartSlotCompanionCall
import Mathlib.Tactic

/-! A compiled call on the same six-field arena as the chart, allowing arbitrary native releases. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

open Merger.Physical (Extends)

theorem extract (f : Names)
    (copy : ∀i v,h.lookup i=some v → k.lookup (f i)=some (HeapFrame.row f v)) :
    ∃J,Extends J k ∧ Embeds f ∅ h J := by
  let S := h.keys.image f
  have sub : S⊆k.keys := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp hj
    exact Finmap.mem_of_lookup_eq_some (copy _ _ rd)
  let J := Arena.clearedRows k (k.keys\S).toList
  have read (i) : J.lookup i=if i∈k.keys\S then none else k.lookup i := by
    simp only [J,Arena.clearedRows_lookup,Finset.mem_toList]
  refine ⟨J,?_,?_,by simp,?_,by simp⟩
  · intro i v hit
    rw [read] at hit
    split at hit <;> simp_all
  · change J.keys=(∅ : Rows 9).keys ∪ S
    simp only [Finmap.keys_empty,Finset.empty_union]
    ext i
    rw [Finmap.mem_keys,Finmap.mem_iff,read]
    by_cases yes : i∈S
    · simp [yes]
      exact Finmap.mem_iff.mp (sub yes)
    by_cases live : i∈k.keys
    · simp [yes,live]
    simp [yes,live]
    exact fun _ eq => live (Finmap.mem_of_lookup_eq_some eq)
  intro i v hit
  have yes : f i∈S := Finset.mem_image_of_mem _ (Finmap.mem_of_lookup_eq_some hit)
  simp [read,yes,copy _ _ hit]

abbrev Packed (R : ℕ) := Host (R+10)

def packed (P : Code R) := Lift.program (call P)
def native (s : Packed R) (h : Rows 9) : Raw R := input (window s h)

theorem word_trans (f g : Names) (w : Word) :
    word (f.trans g) w=word g (word f w) := by cases w <;> rfl

theorem packed_runs (P : Code R) {s : Packed R} {t : Raw R} {time peak}
    {m frame : Rows 6} {mate : ℕ → ℕ} (start : Start s m frame h mate)
    (go : P.Runs (native s h) t time peak) :
    ∃u k K next f J,(packed P).Runs s u (13244*time+2814) (s.size+88*time+20) ∧
      Start u k frame K next ∧ Extends J K ∧ Embeds f ∅ t.heap J ∧
      (∀i∈h.keys,f i=i) ∧ (∀i,u.reg (Lift.reg (pin i))=word f (t.reg i)) ∧
      Kept h m mate K k next := by
  obtain ⟨v,g,main,held,ports,rows⟩ :=
    call_runs P (s:=window s h) start.ready go
  obtain ⟨u,k,b,K,next,sim,out⟩ := translated (growing_call P) main start.ready start.data
  have live := opened_out main start.ready (growing_call P)
  have opened := renamed_opened (a:=v) live out.image
  have eq : u.reg ∘ Lift.reg=HeapFrame.row b v.reg := funext out.heap.ports
  have copy : ∀i v,t.heap.lookup i=some v →
      K.lookup ((g.trans b) i)=some (HeapFrame.row (g.trans b) v) := by
    intro i v rd
    have ren : HeapFrame.row (g.trans b) v=HeapFrame.row b (HeapFrame.row g v) :=
      funext (fun j => word_trans ..)
    rw [ren]
    exact out.image.localRow _ _ (rows _ _ rd)
  obtain ⟨J,sub,emb⟩ := extract _ copy
  refine ⟨u,k,K,next,g.trans b,J,sim.mono (by omega) (by omega),⟨?_,?_⟩,
    sub,emb,?_,?_,out.retains⟩
  · rw [eq];exact opened
  · rw [eq];exact out.heap
  · intro i hi
    exact (congrArg b (held _ hi)).trans (out.held _ hi)
  intro i
  rw [out.heap.ports,row_apply,ports,word_trans]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
