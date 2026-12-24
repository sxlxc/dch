module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecOne
import Mathlib.Tactic

/-! Both conditional searches share the disconnected heap and preserve the reported hull window. -/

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

variable {w : Prepared root I J K G u b p pkt h g x y a lo hi vs done_}
variable {s : Device}
variable {s : Slate}

def survey := Routine.seq (aux 6) (one false) (one true)

theorem Prepared.survey_runs
    (w : Prepared root I J K G u b p pkt h g x y a lo hi vs done_)
    (inc : Contains done_ s.heap)
    (nil : s.reg (aux 6) = .nil)
    (slots : ∀ d, Slot x a.pivot d (s.reg (aux (ownerSlot d)))) :
    ∃ v k₁ k₂, survey.Runs s v (k₁+k₂+651) (s.size+3) ∧ v.heap = s.heap ∧
      v.reg (aux 6) = .nil ∧ Saved x y J G a.pivot false v.reg k₁ (Measured s.heap J.points) ∧
        Saved x y J G a.pivot true v.reg k₂ (Measured s.heap J.points) := by
  obtain ⟨u,k₁,go,hp,left,keep⟩ := w.one_runs inc nil (slots false)
  have hits : Slot x a.pivot true (u.reg (aux (ownerSlot true))) := by
    rw [keep _ (by decide) (by decide)];exact slots true
  obtain ⟨v,k₂,run,hp',right,stable⟩ := w.one_runs (s:=u) (hp.symm ▸ inc)
    ((keep 6 (by decide) (by decide)).trans nil) hits
  rw [hp] at right
  have sz : u.size = s.size := congrArg (fun h : Heap => h.keys.card) hp
  refine ⟨v,k₁,k₂,(Routine.seq_runs _ go run).mono (by omega) (by omega),hp'.trans hp,
    (stable 6 (by decide) (by decide)).trans ((keep 6 (by decide) (by decide)).trans nil),?_,right⟩
  unfold Saved
  rw [stable (ownerSlot false) (by decide) (by decide),stable (west false) (by decide) (by decide),
    stable (east false) (by decide) (by decide)]
  exact left

def findBoth := Routine.seq (front 19) (save.toRoutine (front 19)) (Banks.join unhook survey (aux 6))
abbrev frontView (s : Whole) := s.base (R:=WFront) (K:=WSlate)
abbrev extraView (s : Whole) := s.extra (R:=WFront) (K:=WSlate)

structure Surveyed (root : ℕ) (I J : Inputs) (K G : Finset Point) (u : Name)
    (b : Bool) (p : Point) (pkt : List Point) (h g f : Heap) (s t : Whole) (x y : Data)
    (a : Anchors) (lo hi : Loc) (vs : List Loc) (done_ : Heap) (k₁ k₂ : ℕ) : Prop where
  phase : ∃ old tab patch e,
    Unhooked root I J K G u b p pkt h g f (frontView s) (frontView t) x old a lo hi tab patch vs e done_ ∧
    y.lane = old.lane ∧ y.cuts = old.cuts
  ready : Prepared root I J K G u b p pkt h g x y a lo hi vs done_
  null : t.reg (port 6) = .nil
  left : Saved x y J G a.pivot false (extraView t) k₁
  right : Saved x y J G a.pivot true (extraView t) k₂

variable {s t : Whole}

theorem Inside.findBoth_runs (w : Inside root I J K G u b false p pkt h g x a lo hi)
    (sp : Split s.heap g f) (ptr : s.reg (front 0) = .ptr (u p))
    (top : s.reg (front 9) = .ptr root) (input : Supplied D f (s.reg (front 1)) false pkt) :
    ∃ t y vs done_ k₁ k₂,
      findBoth.Runs s t (104*pkt.length+1242+k₁+k₂) (s.size+4*pkt.length+1) ∧
        Surveyed root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ := by
  obtain ⟨r,first,nil,slots⟩ := w.save_runs sp ptr
  obtain ⟨v,m,tab,patch,vs,e,done_,go,phase⟩ :=
    w.unhook_runs (s:=frontView s) sp ptr top input
  obtain ⟨y,lane,cuts,ready⟩ := phase.ready
  let z : Slate := ⟨r,v.heap⟩
  have inc : Contains done_ z.heap := fun _ _ rd => phase.split.read rd
  obtain ⟨t,k₁,k₂,run,hp,blank,left,right⟩ := ready.survey_runs (s:=z) inc nil slots
  have rest := Banks.runs (aux 6) go run
  let out := Banks.store v.reg t.reg t.heap
  have eq : frontView out = v := by
    change ((⟨v.reg,t.heap⟩ : FrontMem).extend t.reg).base (R:=WFront) (K:=WSlate) = v
    rw [Store.base_extend]
    change t.heap = v.heap at hp
    rw [hp]
  have e' : extraView out = t.reg := funext (Banks.right_reg v.reg t.reg t.heap)
  have sz : z.size + 4 = s.size + 4*pkt.length := phase.size
  have before : (frontView s).size = s.size := rfl
  refine ⟨out,y,vs,done_,k₁,k₂,(Routine.seq_runs _ first rest).mono (by omega) (by omega),
    ⟨m,tab,patch,e,by rw [eq];exact phase,lane,cuts⟩,ready,?_,?_,?_⟩
  · exact (congrFun e' _).trans blank
  · rw [e']; exact left.drop
  rw [e'];exact right.drop

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
