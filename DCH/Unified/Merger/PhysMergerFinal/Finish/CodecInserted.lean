module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecPositions
import Mathlib.Tactic

/-! Assigning the four cells of a relocated bridge preserves all other slots, even when two of these cells share a row. -/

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
open Start.Bridge
open DCH.Merger.Physical
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open DCH.JoinDelete.Physical (Directory)
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
open Set Overlay
variable {b : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params} {p : Point} {k : ℕ}
  {A B : Inputs} {S T : Finset Point} {o : OwnerRec} {z : SiteData}
  {src dst : Loc} {item : Event} {done_ q : Heap} {D : Directory} {u' : Name}
  {k₁ k₂ : ℕ} {s t : Whole} {win : Hull.Window} {ll rr : Option Refit}
  {stream : List Loc} {α β : ℕ} {idx : IncidentRec} {tab : IncidentTable}
  (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)


open ArchivePath TaggedLane Crossing
variable {tab₀ : IncidentTable} {base outer : Heap} {col : Fin 4} {j : Fin 10}
  {os : List OwnerRec} {ws : Port → Word}

variable {reg : Fin WSlate → Word} {z₀ : Refit} {opt : Option Refit} {current : Heap}
  {seat : IncidentTable} {new_ : OwnerRec}

theorem insert_slot (k : IncidentTable) (c : Fin 4) :
    occupant (k.assign o v) c =
      if (k (finger o c)).addr = (k v).addr then some o.addr else occupant (k v) c := by
  fin_cases c <;> rfl

theorem subset_seated (z : Option Refit) (os : List OwnerRec) : os ⊆ seated z os := by
  cases z <;> simp [seated]

theorem owner_in (mo : o ∈ DisjointCoreFront.owners x) :
    o.addr ∈ x.both.flatMap SiteData.ids := by
  obtain ⟨z,m,e⟩ := List.mem_filterMap.mp mo
  exact List.mem_flatMap.mpr ⟨_,m,by simp [SiteData.ids,e]⟩

variable (stk : Stock x y root h done_ a lo hi vs tab tab₀)
include stk

theorem Stock.index_owner (mv : v ∈ y.all) (mo : o ∈ DisjointCoreFront.owners x) :
    (tab v).addr ≠ o.addr := by
  intro eq
  apply stk.off_index (ll:=none) (rr:=none) (stream:=[]) mv
  rw [eq,Data.ids,both_ids]
  exact List.mem_cons.mpr (.inr (List.mem_append_right _ (owner_in mo)))

theorem Stock.insert (h₀ : Table y tab seat os current)
    (m : v ∈ y.all) (mem : ∀ c, finger o c ∈ y.all)
    (sep : Distinct (o::os)) : Occupied (o::os) v (seat.assign o v) := by
  intro c i
  rw [insert_slot,h₀.addr,h₀.addr,
    if_congr (show (tab (finger o c)).addr = (tab v).addr ↔ finger o c = v from
      ⟨stk.index_inj (mem c) m,fun e => by rw [e]⟩) rfl rfl]
  split
  · rename_i hit
    constructor
    · intro e
      exact ⟨_,List.mem_cons_self,hit,Option.some.inj e⟩
    rintro ⟨q,mq,key,rfl⟩
    rw [sep _ List.mem_cons_self _ mq c (hit.trans key.symm)]
  rename_i ne
  rw [h₀.exact_ _ m c i]
  constructor
  · rintro ⟨q,mq,key,rfl⟩
    exact ⟨q,.tail _ mq,key,rfl⟩
  rintro ⟨q,mq,key,rfl⟩
  exact ⟨q,(List.mem_cons.mp mq).resolve_left (fun e => ne (e ▸ key)),key,rfl⟩

theorem Stock.apply_plan (h₀ : Table y tab seat os current)
    (plan : Planned x y J G a.pivot d reg k done_ opt)
    (sep : Distinct (seated opt os)) :
    ∃ dst, Table y tab dst (seated opt os) (Applied current opt) := by
  cases opt with
  | none => exact ⟨seat,h₀⟩
  | some z =>
    obtain ⟨_,paths,good,l,r,item,_,_,_,hit,_⟩ := plan
    have mo : z.old ∈ byContact x a.pivot d := by rw [good];simp
    have old := List.mem_toFinset.mp (Finset.mem_filter.mp mo).1
    obtain ⟨spec,ll',rr'⟩ := hit.spec
    have all := spec.members
    rw [ll',rr'] at all
    change [z.l,z.r,z.old.leftSrc,z.old.rightSrc] ⊆ y.all at all
    simp only [List.cons_subset,List.nil_subset,and_true] at all
    obtain ⟨left,right,src,dst⟩ := all
    have mem (c : Fin 4) : finger z.result c ∈ y.all := by
      fin_cases c
      · exact left
      · exact right
      · exact src
      exact dst
    refine ⟨seat.assign z.result,h₀.addr,h₀.left,h₀.right,h₀.hits,?_,
      fun v m => stk.insert h₀ m mem sep⟩
    intro v mv
    let heap₀ := updField current (some z.old.addr) 0 (.ptr z.l.node)
    let heap₁ := updField heap₀ (some z.old.addr) 1 (.ptr z.r.node)
    have off : some z.old.addr ≠ some (tab v).addr :=
      mt Option.some.inj (stk.index_owner mv old).symm
    have lk : heap₁.lookup (seat v).addr = some (incidentRow (seat v)) := by
      rw [h₀.addr]
      exact (updField_lookup_ne _ _ off).trans ((updField_lookup_ne _ _ off).trans (h₀.read _ mv))
    have pos (i : ℕ) (w : Loc) (m : w ∈ y.all) (p : Via done_ w i) : i = (seat w).addr :=
      (stk.indexed m p).trans (h₀.addr w).symm
    rw [←h₀.addr]
    simp only [Applied,Refit.retie,pos _ _ left paths.left,pos _ _ right paths.right,
      pos _ _ src paths.before,pos _ _ dst paths.after]
    exact setOwners_read (a:=seat z.l) (b:=seat z.r) (c:=seat z.old.leftSrc)
      (d:=seat z.old.rightSrc) (o:=z.old) lk

include w
theorem Repaired.table (logic : Logical (Codec.candidate x y ll rr stream) J G u') :
    ∃ dst, Table y tab dst (DisjointCoreFront.owners (Codec.candidate x y ll rr stream))
      (dressed ll rr done_) := by
  obtain ⟨_,_,a,b⟩ := w.prior
  have distinct := w.distinct logic
  obtain ⟨t,first⟩ := w.before_table stk
  obtain ⟨_,one⟩ := stk.apply_plan first a (distinct.sub (subset_seated ..))
  obtain ⟨dst,two⟩ := stk.apply_plan one b distinct
  refine ⟨dst,two.addr,two.left,two.right,two.hits,two.read,?_⟩
  intro v mv c i
  rw [two.exact_ v mv]
  simp only [w.seats (stream:=stream)]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
