module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecSearch
import Mathlib.Tactic

/-! Save the pivot's two incident crossing pointers before unlinking the spent locator. -/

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
abbrev WDevice := 16 + Queue.R
abbrev WSlate := 7 + WDevice
abbrev Slate := Store WSlate 10
abbrev WFront := (140 + R_win) + 124
abbrev WWhole := WFront + WSlate
abbrev Whole := Store WWhole 10

abbrev aux (i : Fin 7) := Fin.castAdd WDevice i
abbrev ask := Banks.right 7 WDevice
abbrev port (i : Fin 7) := Banks.right WFront WSlate (aux i)
abbrev front (i : Fin 140) := Fin.castAdd WSlate (arg i)
abbrev ownerSlot (d : Bool) : Fin 7 := if d then 1 else 0
abbrev west (d : Bool) : Fin 7 := if d then 4 else 2
abbrev east (d : Bool) : Fin 7 := if d then 5 else 3

def Slot (x : Data) (v : Loc) (d : Bool) (value : Word) : Prop :=
  (value = .nil ∧ byContact x v d = ∅) ∨
    ∃ o, value = .ptr o.addr ∧ byContact x v d = {o}

theorem slot_of (logic : Logical x I K u) {addr : Option ℕ}
    (map : addr.toFinset = (byContact x v d).image OwnerRec.addr) :
    Slot x v d (optPtr addr) := by
  rcases (byContact x v d).eq_empty_or_nonempty with e|⟨o,m⟩
  · have nil : addr = none := by cases addr <;> simp_all
    exact .inl ⟨by rw [nil];rfl,e⟩
  have eq : byContact x v d = {o} := by
    ext q
    rw [Finset.mem_singleton]
    refine ⟨fun n => ?_,fun eq => eq.symm ▸ m⟩
    obtain ⟨a,b⟩ := Finset.mem_filter.mp n
    obtain ⟨c,f⟩ := Finset.mem_filter.mp m
    exact owner_unique logic (List.mem_toFinset.mp a) (List.mem_toFinset.mp c) (b.trans f.symm)
  have mem : o.addr ∈ addr.toFinset := by rw [map,eq];simp
  have some_ : addr = some o.addr := by simpa using mem
  exact .inr ⟨o,by rw [some_];rfl,eq⟩

theorem Slot.mem {w : Word} (slot : Slot x v d w) (ptr : w = .ptr o.addr)
    (lay : HistoricalLayout x root I K u h) (mem : o ∈ DisjointCoreFront.owners x) :
    o ∈ byContact x v d := by
  rcases slot with ⟨nil,_⟩|⟨r,rd,s⟩
  · rw [ptr] at nil; contradiction
  obtain ⟨_,_,_,live,_⟩ := lay.physical
  have m : r ∈ byContact x v d := by rw [s];simp
  exact owner_injective live.graph lay.logical (List.mem_toFinset.mp (Finset.mem_filter.mp m).1)
    mem (Word.ptr.inj (rd.symm.trans ptr)) ▸ m

def save : Step WWhole 10 := .seqList [
  .read (front 0) 6 (port 6),.read (port 6) 0 (port 0),.read (port 6) 1 (port 1),
  .clear (port 6)]

variable {s : Whole}

theorem Inside.save_runs (inside : Inside root I J K G u b false p pkt h g x a lo hi)
    (sp : Split s.heap g f) (ptr : s.reg (front 0) = .ptr (u p)) :
    ∃ reg : Fin WSlate → Word,
      (save.toRoutine (front 19)).Runs s ((s.base (R:=WFront) (K:=WSlate)).extend reg) 8 s.size ∧
      reg (aux 6) = .nil ∧ ∀ d, Slot x a.pivot d (reg (aux (ownerSlot d))) := by
  obtain ⟨_,_,_,_,_,_,post_⟩ := inside.slab
  obtain ⟨_,_,tab,live,ov⟩ := post_.full inside.complete
  obtain ⟨pre,post,eq⟩ := post_.near.span
  have mp : a.pivot ∈ x.all := inAll (b:=b) (by simp [eq])
  obtain ⟨row,rd,_,il,_⟩ := (vertex live ov mp).loc
  obtain ⟨_,rp,fp⟩ := ov.read (live.placed.rows a.pivot (List.mem_toFinset.mpr mp))
  rw [←inside.pointer] at ptr
  let t := (((s.put (port 6) (.ptr (tab a.pivot).addr)).put (port 0)
    (optPtr (tab a.pivot).contactLeft)).put (port 1)
      (optPtr (tab a.pivot).contactRight)).put (port 6) .nil
  have ev : save.exec s = some t := by
    simp +decide [save,Step.seqList,Step.exec,Store.put,ptr,sp.read (inside.packed.read rd),
      sp.read (inside.packed.read rp),il,fp 0 (by decide),fp 1 (by decide),t,incidentRow,
      compress_other (k:=0) (by decide),compress_other (k:=1) (by decide),
      compress_other (k:=6) (by decide)]
  have same : t.base (R:=WFront) (K:=WSlate) = s.base (R:=WFront) (K:=WSlate) := by
    have ne (i : Fin WFront) (j : Fin 7) : Fin.castAdd WSlate i ≠ port j := by
      intro e; have h := congrArg Fin.val e; change i.val = WFront + j.val at h;omega
    apply (Store.mk.injEq ..).mpr
    refine ⟨?_,rfl⟩
    funext i; simp [t,Store.put,ne]
  obtain ⟨l,r,_,_⟩ := live.owners _ mp
  refine ⟨t.extra (R:=WFront) (K:=WSlate),?_,?_,?_⟩
  · rw [←same,Store.extend_base]
    exact (Step.sound _ (front 19) ev).1.mono (by decide) le_rfl
  · change t.reg (port 6) = .nil
    simp [t,Store.put]
  intro d
  change Slot x a.pivot d (t.reg (port (ownerSlot d)))
  cases d <;> simp +decide [ownerSlot,t,Store.put]
  · exact slot_of inside.layout.logical l
  exact slot_of inside.layout.logical r

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
