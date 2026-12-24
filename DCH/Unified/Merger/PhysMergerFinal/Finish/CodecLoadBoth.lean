module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecRetie
import Mathlib.Tactic

/-! Read all incident slots, then commit the writes on the occupied sides and preserve the frame. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Set Overlay
variable {S T : Finset Point} {o : OwnerRec} {z₀ : SiteData}

open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
variable {A B : Inputs} {q : Point}

open Start.Bridge
open SymbolicBridgeSearch (SymSep SymSepRow)
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {pool : Finset Point} {item : Event} {m n : Mem}

open GuardWindow MergerBands DCH.Merger.Physical
open GuardWindow.Queue (Sound Ticket contact)
variable {answer : SearchResult} {qry : Update.Query}

variable {t : Device} {src dst : Loc}

variable {done_ : Heap}

open Crossing
variable {k₁ k₂ : ℕ} {s t : Whole}

variable {s t : Slate} {z : Refit} {opt : Option Refit}

def grab (d : Bool) := ifEq (aux (ownerSlot d)) (aux 6)
  (Routine.skip WSlate 10) ((fetch d).toRoutine (aux 6))
def applyRows (d : Bool) := ifEq (aux (ownerSlot d)) (aux 6)
  (Routine.skip WSlate 10) ((bindRows d).toRoutine (aux 6))

def Loaded (d : Bool) (reg : Fin WSlate → Word) : Option Refit → Prop
  | none => reg (aux (ownerSlot d)) = .nil
  | some z => z.args d reg ∧ z.places d reg

def Applied (h : Heap) : Option Refit → Heap
  | none => h
  | some z => z.retie h

theorem Planned.change {l r : Fin WSlate → Word}
    (plan : Planned x y J G v d l k h opt) (keep : ∀ i, r (aux i) = l (aux i)) :
    Planned x y J G v d r k h opt := by
  cases opt <;> simp only [Planned,Refit.args,keep] <;> exact plan

theorem Loaded.change {l r : Fin WSlate → Word}
    (loaded : Loaded d l opt) (keep : ∀ i, r (aux i) = l (aux i))
    (same : ∀ i, r (cell d i) = l (cell d i)) :
    Loaded d r opt := by
  cases opt <;> simp only [Loaded,Refit.args,Refit.places,keep,same] <;> exact loaded

theorem grab_runs (sp : Split s.heap h f) (nil : s.reg (aux 6) = .nil)
    (plan : Planned x y J G v d s.reg k h opt) :
    ∃ t, (grab d).Runs s t 20 s.size ∧ t.heap = s.heap ∧ Loaded d t.reg opt ∧
      (∀ i, t.reg (aux i) = s.reg (aux i)) ∧
      (∀ i, t.reg (cell (!d) i) = s.reg (cell (!d) i)) := by
  cases opt with
  | none =>
    exact ⟨s,(ifEq_true (Q:=(fetch d).toRoutine (aux 6))
      (plan.1.trans nil.symm) (Routine.skip_runs s)).mono (by decide) (max_le le_rfl le_rfl),
      rfl,plan.1,fun _ => rfl,fun _ => rfl⟩
  | some z =>
    obtain ⟨t,run,hp,places,keep,same⟩ := fetch_runs sp plan.1 plan.2.1
    have ne : s.reg (aux (ownerSlot d)) ≠ s.reg (aux 6) := by rw [plan.1.1,nil];simp
    exact ⟨t,(ifEq_false (P:=Routine.skip WSlate 10) ne run).mono le_rfl (max_le le_rfl le_rfl),
      hp,⟨(plan.change keep).1,places⟩,keep,same⟩

theorem applyRows_runs (sp : Split s.heap g f) (nil : s.reg (aux 6) = .nil)
    (loaded : Loaded d s.reg opt) (keys : g.keys = h.keys)
    (plan : Planned x y J G v d s.reg k h opt) :
    ∃ t, (applyRows d).Runs s t 12 s.size ∧ Split t.heap (Applied g opt) f ∧
      t.reg = s.reg ∧ (Applied g opt).keys = g.keys ∧ t.size = s.size := by
  cases opt with
  | none =>
    exact ⟨s,(ifEq_true (Q:=(bindRows d).toRoutine (aux 6)) (plan.1.trans nil.symm)
      (Routine.skip_runs s)).mono (by decide) (max_le le_rfl le_rfl),sp,rfl,rfl,rfl⟩
  | some z =>
    have live : z.present g := by
      simpa only [Refit.present,←Finmap.mem_keys,keys] using plan.2.1.stored
    have present : z.present s.heap := by
      rw [sp.eq]
      exact ⟨Finmap.mem_union.mpr (.inl live.1),Finmap.mem_union.mpr (.inl live.2.1),
        Finmap.mem_union.mpr (.inl live.2.2.1),Finmap.mem_union.mpr (.inl live.2.2.2.1),
        Finmap.mem_union.mpr (.inl live.2.2.2.2)⟩
    have ne : s.reg (aux (ownerSlot d)) ≠ s.reg (aux 6) := by rw [plan.1.1,nil];simp
    have run := bindRows_runs present loaded.1 loaded.2
    exact ⟨_,(ifEq_false (P:=Routine.skip WSlate 10) ne run).mono le_rfl (max_le le_rfl le_rfl),
      Refit.split sp live,rfl,z.keys _,congrArg Finset.card (z.keys _)⟩

def retieBoth := Routine.seq (aux 6) (grab false) (.seq (aux 6) (grab true)
  (.seq (aux 6) (applyRows false) (applyRows true)))

theorem retieBoth_runs {l r : Option Refit} (sp : Split s.heap h f) (nil : s.reg (aux 6) = .nil)
    (left : Planned x y J G v false s.reg k₁ h l)
    (right : Planned x y J G v true s.reg k₂ h r) :
    ∃ t, retieBoth.Runs s t 67 s.size ∧ Split t.heap (Applied (Applied h l) r) f ∧
      (∀ i, t.reg (aux i) = s.reg (aux i)) ∧ t.size = s.size := by
  obtain ⟨m₁,a,hp,L,reg₁,_⟩ := grab_runs sp nil left
  have part : Split m₁.heap h f := hp.symm ▸ sp
  obtain ⟨m₂,b,hp',R,reg₂,keep⟩ := grab_runs part ((reg₁ _).trans nil) (right.change reg₁)
  have same i := (reg₂ i).trans (reg₁ i)
  have p : Split m₂.heap h f := hp'.symm ▸ part
  obtain ⟨m₃,c,new,reg₃,keys,sz⟩ := applyRows_runs p ((same _).trans nil)
    (L.change reg₂ keep) rfl (left.change same)
  obtain ⟨t,d,final,reg₄,_,size⟩ := applyRows_runs new (by rw [reg₃,same,nil])
    (by rw [reg₃]; exact R) keys (right.change (fun i => (congrFun reg₃ _).trans (same i)))
  have sz' : m₁.size = s.size := congrArg (fun h : Heap => h.keys.card) hp
  have eq : m₂.size = m₁.size := congrArg (fun h : Heap => h.keys.card) hp'
  exact ⟨t,(Routine.seq_runs _ a (Routine.seq_runs _ b (Routine.seq_runs _ c d))).mono
    le_rfl (by omega),final,fun i => by rw [reg₄,reg₃,same],by omega⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
