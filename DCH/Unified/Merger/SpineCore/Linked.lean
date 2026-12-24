module
public import DCH.Unified.Merger.SpineCore.CutPass
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

open DisjointCoreCreate
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Returned values)

structure Linked (x : Data) (r : ℕ) (g h : Heap) : Prop extends Mask g h (schedule x) where
  header : h.lookup r = some (headerRow x)
  links : SitesLinked x h
  endpoints : CutEndpoints x h
  unique : ((spine x).map SiteData.addr).Nodup
  elsewhere : ∀ i, i ∉ (spine x).map SiteData.addr → i ∉ Ends.cuts x → h.lookup i = g.lookup i

  initial : x.presentation = none

def link : Code := .seq 8 thread Ends.both
def linkRoutine := inCore link

variable {x : Data} {g base f : Heap} {r : ℕ} {tab : IncidentTable}
  {I : Inputs} {u : Name} {K : Finset Point}

theorem link_runs {s : Bank} (live : LiveGraph x r base g tab) (logic : Logical x I K u)
    (initial : x.presentation = none) (sp : Split s.heap g f) (cur : (small s).reg 9 = .ptr r) :
    ∃ t h, linkRoutine.Runs s t (8477 * volume I) s.size ∧ Split t.heap h f ∧
      Linked x r g h ∧ (small t).reg 0 = (small s).reg 0 ∧ (small t).reg 9 = .ptr r := by
  obtain ⟨y,_,one,part,m,tape,top⟩ := thread_runs (s:=small s) live initial sp cur
  obtain ⟨z,k,two,out,mask,p,q,hdr,ends,off⟩ := Ends.both_runs live m.toMask part
    (top.trans cur) m.header logic
  have pos : 1 ≤ volume I := by unfold volume;omega
  have size := logic.size
  have cap := logic.capacity
  unfold slots at cap
  have run : link.Runs (small s) z (8477 * volume I) s.size :=
    (Routine.seq_runs 8 one two).mono (by omega) (max_le le_rfl one.output_size)
  obtain ⟨t,go,eq⟩ := inCore_runs run
  subst z
  refine ⟨_,_,go,out,⟨mask,hdr,?_,ends,m.unique,
    fun i n e => (off i e).trans (m.elsewhere i n),initial⟩,p.trans tape,q⟩
  intro l v w cut
  have mv := (spine_scan x).sub (show v ∈ spine x by simp [cut])
  have away := (Ends.reserved live.graph).2 v.addr
    (List.mem_flatMap.mpr ⟨v,mv,List.mem_cons_self⟩)
  rw [off _ away]
  exact m.links l v w cut

def createLinkedRoutine : Routine R_core 10 :=
  .seq (Bands.pin 8) createCoreRoutine linkRoutine
def linkCost := (MergerReplace.allowance 8478).val


private theorem budget {c m n f w k : ℕ} (pos : 1 ≤ n) (sz : m ≤ c*n+f) (paid : w+k ≤ c*n) :
    max (c*n+f) m ≤ (c+linkCost)*n+f ∧ w+1+8477*n+k ≤ (c+linkCost)*n := by
  have step : 8478*n ≤ linkCost*n := Nat.mul_le_mul_right _ (MergerReplace.allowance _).property
  rw [Nat.add_mul];omega

private theorem afterCore {d : Directory} {s y : Bank} {r k w rate : ℕ} (P : Routine R_core 10)
    (go : P.Runs s y w (rate * volume I + f.keys.card))
    (cur : (small y).reg 9 = .ptr r) (rep : InitialRep d r I u k g)
    (report : Returned (values d I ∅ u) y.heap g f ((small y).reg 0) I.visible)
    (paid : w + k ≤ rate * volume I) :
    ∃ t r u k h w, (Routine.seq (Bands.pin 8) P linkRoutine).Runs s t w ((rate+linkCost) * volume I + f.keys.card) ∧
      (small t).reg 9 = .ptr r ∧
      (∃ x base tab g, LiveGraph x r base g tab ∧ Logical x I ∅ u ∧ Bases d I x g ∧
        k = charge I x ∧ Linked x r g h) ∧
      Returned (values d I ∅ u) t.heap h f ((small t).reg 0) I.visible ∧
      w + k ≤ (rate+linkCost) * volume I := by
  obtain ⟨x,base,tab,live,logic,dir,cost,initial⟩ := rep.layout
  obtain ⟨a,eq,sep,off,tape⟩ := report.parts
  obtain ⟨sp,af⟩ := (Split.swap ⟨eq,sep⟩ off)
  obtain ⟨t,h,run,out,linked,p,q⟩ := link_runs (s:=y) live logic initial sp cur
  obtain ⟨final,hf⟩ := out.swap af
  have sz := go.output_size
  have pos : 1 ≤ volume I := by unfold volume;omega
  have cap := budget pos sz paid
  exact ⟨t,r,u,k,h,_,(Routine.seq_runs (Bands.pin 8) go run).mono le_rfl cap.1,q,
    ⟨_,_,_,_,live,logic,dir,cost,linked⟩,⟨a,final.eq,final.sep,hf,by rw [p];exact tape⟩,cap.2⟩

theorem createLinked_runs (d : Directory) (I : Inputs) (s : Bank) (f : Heap) (a b : List ℕ)
    (legal : I.Legal) (heap : s.heap = f) (ds : DirStored10 d f I.points)
    (left : Packet10 d f (s.reg ⟨0,by have := hregs;omega⟩) I.left a)
    (right : Packet10 d f (s.reg ⟨1,by have := hregs;omega⟩) I.right b)
    (na : a.Nodup) (nb : b.Nodup) :
    ∃ t r u k h w, createLinkedRoutine.Runs s t w ((C_create + linkCost) * volume I + f.keys.card) ∧
      (small t).reg 9 = .ptr r ∧
      (∃ x base tab g, LiveGraph x r base g tab ∧ Logical x I ∅ u ∧ Bases d I x g ∧
        k = charge I x ∧ Linked x r g h) ∧
      Returned (values d I ∅ u) t.heap h f ((small t).reg 0) I.visible ∧
      w + k ≤ (C_create + linkCost) * volume I := by
  obtain ⟨y,r,u,k,g,w,go,cur,rep,report,paid⟩ :=
    createInitial_runs d I s f a b legal heap ds left right na nb
  exact afterCore createCoreRoutine go cur rep report paid

end DCH.Unified.Merger.SpineCore.Init
