module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecFetch
import Mathlib.Tactic

/-! Install the new contacts in the original owner and restore its four back pointers without allocating. -/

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

def Refit.retie (z : Refit) (h : Heap) :=
  let l := updField h (some z.old.addr) 0 (.ptr z.l.node)
  let r := updField l (some z.old.addr) 1 (.ptr z.r.node)
  let a := updField r (some z.ll) 0 (.ptr z.old.addr)
  let b := updField a (some z.rr) 1 (.ptr z.old.addr)
  let c := updField b (some z.aa) 2 (.ptr z.old.addr)
  updField c (some z.bb) 3 (.ptr z.old.addr)

@[simp] theorem Refit.keys (z : Refit) (h : Heap) : (z.retie h).keys = h.keys := by
  simp [retie]

theorem Refit.packed (z : Refit) (mask : Compressed y h g) :
    Compressed y (z.retie h) (z.retie g) := by
  unfold retie
  repeat' first | exact mask | apply Packed.update | exact fun _ _ _ => by decide

theorem Refit.split (sp : Split h g f) (live : z.present g) :
    Split (z.retie h) (z.retie g) f := by
  obtain ⟨a,b,c,d,e⟩ := live
  unfold retie
  repeat' first | exact sp | apply Split.poke
  all_goals
    rintro _ ⟨⟩
    rw [←Finmap.mem_keys]
    simp only [updField_keys,Finmap.mem_keys]
    assumption

def bindRows (d : Bool) : Step WSlate 10 := .seqList [
  .write (aux (ownerSlot d)) 0 (aux (west d)),.write (aux (ownerSlot d)) 1 (aux (east d)),
  .write (cell d 0) 0 (aux (ownerSlot d)),.write (cell d 1) 1 (aux (ownerSlot d)),
  .write (cell d 2) 2 (aux (ownerSlot d)),.write (cell d 3) 3 (aux (ownerSlot d))]

theorem write_at {i j : Fin WSlate} {a : ℕ} {w : Word} {f : Fin 10}
    (ptr : s.reg i = .ptr a) (value : s.reg j = w) (m : a ∈ s.heap.keys) :
    (Step.write i f j).exec s = some { s with heap := updField s.heap (some a) f w } := by
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
  simp [Step.exec,ptr,value,rd,updField]

theorem bindRows_runs (live : z.present s.heap) (args : z.args d s.reg)
    (places : z.places d s.reg) :
    ((bindRows d).toRoutine (aux 6)).Runs s ⟨s.reg,z.retie s.heap⟩ 11 s.size := by
  obtain ⟨a,b,c,e,f⟩ := live
  obtain ⟨slot,l,r⟩ := args
  obtain ⟨ll,rr,aa,bb⟩ := places
  let s₁ := {s with heap := updField s.heap (some z.old.addr) 0 (.ptr z.l.node)}
  let s₂ := {s with heap := updField s₁.heap (some z.old.addr) 1 (.ptr z.r.node)}
  let s₃ := {s with heap := updField s₂.heap (some z.ll) 0 (.ptr z.old.addr)}
  let s₄ := {s with heap := updField s₃.heap (some z.rr) 1 (.ptr z.old.addr)}
  let s₅ := {s with heap := updField s₄.heap (some z.aa) 2 (.ptr z.old.addr)}
  have go : (bindRows d).exec s = some ⟨s.reg,z.retie s.heap⟩ := by
    unfold bindRows
    simp only [Step.seqList]
    rw [Step.exec,write_at (s:=s) (f:=0) slot l (Finmap.mem_keys.mpr a),Option.bind_some]
    rw [Step.exec,write_at (s:=s₁) (f:=1) slot r (by simp [s₁,Finmap.mem_keys,a]),Option.bind_some]
    rw [Step.exec,write_at (s:=s₂) (f:=0) ll slot (by simp [s₂,s₁,Finmap.mem_keys,b]),Option.bind_some]
    rw [Step.exec,write_at (s:=s₃) (f:=1) rr slot (by simp [s₃,s₂,s₁,Finmap.mem_keys,c]),Option.bind_some]
    rw [Step.exec,write_at (s:=s₄) (f:=2) aa slot (by simp [s₄,s₃,s₂,s₁,Finmap.mem_keys,e]),Option.bind_some]
    exact write_at (s:=s₅) (f:=3) bb slot (by simp [s₅,s₄,s₃,s₂,s₁,Finmap.mem_keys,f])
  exact (Step.sound _ _ go).1

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
