module

public import DCH.Merger.SearchSpineLoad
import Mathlib.Tactic

/-! Read the bounded run of scan seeds and both endpoint ports from the shared list. The reader needs no copy of the station links. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open ReverseWing Links
variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S}
  {p q r : SiteEnd T S K} {u w i j : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands} {g : Store}
local notation "End" => SiteEnd S T H

variable {part : ss.Local i j} {v : SpliceView} {l r' : Point}

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {book : StationStore} {names : Stations.Names} {data : Stations.Exits}
  {d : Bool} {h : ℝ} {es : List (SiteEnd S T H)} {fuel : ℕ} {z : SiteEnd S T H}

open PointerMachine ClipAccess
variable {guide : Stations.Guide} {nameAt : SiteEnd S T H → ℕ}
  {lo hi saved : Word} {left right saved' : Option Ref} {pins : Point → Ref}
  {contacts : SourceFace.Slots} {ps : List Point} {src : List Physical.Cell}
  {a₀ a₁ a₂ : Physical.Cell} {old : List CutGuard}

structure Leads where
  seed : SeedFields
  port : Ref → EndPort

def Leads.Valid (data : Leads) (ss : Sites table u w) (ports : End → EndPort) :=
  ∀i∈u::ss.records,∃s,data.seed (address w.point i)=some s ∧ s.Valid i ∧ data.port (address w.point i)=ports i

def Leads.load (data : Leads) (g : Store) (side : Bool) (slots : Array ℕ)
    (ll rr : Ref) (l r : Point) : TimeM ℕ (Option StationInput) := do
  TimeM.tick 28
  let some x := data.seed ll | return none
  let some y := data.seed rr | return none
  let out ← walkSeeds g data.seed rr 26 ll
  let route : Router := ⟨side,slots,min x.origin.1 l.1,max y.origin.1 r.1,data.port ll,data.port rr⟩
  pure (out.map fun seeds => ⟨route,x,seeds⟩)

variable {fields : Leads} {port : SiteEnd S T H → EndPort}

theorem walk_seed_fields {read_ : SeedFields}
    (hops : (u::ss.records).IsChain (Adjacent g b))
    (at_ : ∀i∈u::ss.records,∃s,read_ (address b i)=some s ∧ s.Valid i)
    (cap : ss.records.length≤fuel) :
    let out := walkSeeds g read_ (address b w) fuel (address b u)
    (∃xs,out.ret=some xs ∧ List.Forall₂ StationSeed.Valid xs ss.records) ∧
      out.time=16*ss.records.length+8 := by
  induction ss generalizing fuel with
  | done z => cases fuel <;> exact ⟨⟨[],by simp [walkSeeds],.nil⟩,by simp [walkSeeds,Sites.records]⟩
  | @step p q r cell rest ih =>
    have width := cell.width.trans_le rest.order
    have diff : address b p≠address b r := fun eq =>
      width.ne (congrArg (fun z : End => z.point.1) (address_inj _ eq))
    obtain ⟨first,links⟩ := List.isChain_cons_cons.mp hops
    obtain ⟨s,rd,valid⟩ := at_ q (List.mem_cons_of_mem _ List.mem_cons_self)
    cases fuel with
    | zero => simp [Sites.records] at cap
    | succ fuel =>
      obtain ⟨⟨xs,found,correct⟩,price⟩ := ih links (fun i m => at_ i (List.mem_cons_of_mem _ m))
        (fuel:=fuel) (by simpa [Sites.records] using cap)
      simp only [walkSeeds,diff,↓reduceIte,first.1,rd,TimeM.ret_bind,TimeM.ret_pure,
        TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,found,price,Option.map_some,Sites.records,List.length_cons]
      exact ⟨⟨_,rfl,.cons valid correct⟩,by omega⟩

theorem Leads.Valid.read (ok : fields.Valid ss port) (live : Resident g ss rev)
    (fr : FringeInput part rev v l r' V) (shown : v.old∈upperVertices (S∪T : Finset Point))
    (d : Bool) (slots : Array ℕ) :
    let out := fields.load g d slots (address w.point i) (address w.point j) l r'
    (∃x,out.ret=some x ∧ x.head.Valid i ∧ List.Forall₂ StationSeed.Valid x.seeds part.live.records ∧
        x.route=Router.around d slots port i j l r') ∧ out.time≤452 := by
  have bound_ := part.station_bound fr.edit fr.left fr.right fr.first fr.last fr.cuts
    fr.oldGP fr.oldDis fr.separate
  have valid (e) (m : e∈i::part.live.records) :=
    ok _ ((ss.index _).mp (Stations.interval_member part m))
  obtain ⟨x,rx,hx,px⟩ := valid i List.mem_cons_self
  obtain ⟨y,ry,hy,py⟩ := valid j part.live.last_record
  have match_ (e) (m : e∈i::part.live.records) : ∃s,fields.seed (address w.point e)=some s ∧ s.Valid e := by
    obtain ⟨s,h,h',_⟩ := valid e m
    exact ⟨s,h,h'⟩
  obtain ⟨⟨seeds,report,seeds_⟩,time⟩ :=
    walk_seed_fields (fuel:=26) (live.adjacent fr shown) match_ (by omega)
  simp only [Leads.load,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,rx,ry,report,
    TimeM.ret_pure,TimeM.time_pure,Option.map_some,time,hx.1,hy.1,px,py]
  exact ⟨⟨_,rfl,hx,seeds_,rfl⟩,by omega⟩

end Spine
end DCH.Merger.ReversePatch
