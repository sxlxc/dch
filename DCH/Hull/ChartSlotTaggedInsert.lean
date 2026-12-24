module

public import DCH.Hull.ChartSlotCardStore
import Mathlib.Tactic

/-! Tag the new point in the same paid insertion that executes all promotions and updates the ranks. Preserve old cards at their original addresses. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

open Buckets (Config)
variable {c : Config} {p : Point} {k : Rows 6} {K : Rows 9} {next : ℕ → ℕ}
  {d' : JoinDelete.Physical.Directory}

theorem Paired.live (ok : Paired c H w mate d p) : d.base p∈H.keys := by
  obtain ⟨_,found,_⟩ := ok.1
  exact Finmap.mem_of_lookup_eq_some found

def taggedInsert : Controller35 :=
  .seq 0 (((compile makeLeaf).bank 6).bank 3) (.seq 0 putCard (insertReady.bank 3))

structure Spared (H : Rows 9) (m : Rows 6) (mate : ℕ → ℕ)
    (K : Rows 9) (k : Rows 6) (next : ℕ → ℕ) : Prop where
  spare : ∀i∈m,Outside H mate i → k.lookup i=m.lookup i ∧ Outside K next i

set_option maxRecDepth 4096 in
theorem packed_tagged_fresh (v : Tagged hs hp j) (p : Point) (big room fresh_)
    (s : Panel) (ok : Occupied v d db ids (panel s) m w frame H mate)
    (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2)
    (arg : s.reg 32=exponent c p) (handle : s.reg 33=incidence c p)
    (active : c.line (c.tag p)) :
    let b := (v.add p big room fresh_).ret
    let price := (Journal.emitAdd v p big room fresh_).primary
    let es := (v.data.frame.add p big room fresh_).data.primary.births
    ∃t k z K next d' e js,
      taggedInsert.Runs s t (2121*(j+1)+79828*price+668) (s.size+328*price+13) ∧
      Occupied b d' e js (panel t) k z frame K next ∧ Spared H w mate K z next ∧
      Routed v b db e m k H K (t.reg 8) ∧ Group.Native.Commands d' K (t.reg 19) (added p es) ∧
      db.Extends e ∧ d'.base p∉H ∧ Paired c K z next d' p ∧
      (∀c' a,a≠p → Paired c' H w mate d a →
        d'.base a=d.base a ∧ Paired c' K z next d' a) := by
  let input := panel s
  obtain ⟨u,y_,J,uMate,r,base,occ,run,mid_,keep,ext,unused,data_,root,ptr,_,same⟩ :=
    packed_leaf input p x y ok.start
  let dir := withLeaf d p r base occ
  let a : Panel := (u.extend (Store.extra (R:=26) (K:=6) s.base)).extend (Store.extra (R:=32) (K:=3) s)
  have bp : dir.base p=base := Function.update_self ..
  have leaf_located : Located dir J p := by
    unfold Located;rw [bp];exact ⟨_,data_.point,rfl,rfl⟩
  have base_ptr : a.reg 3=.ptr (dir.base p) := by rw [bp];exact ptr
  obtain ⟨l,h,tag,attached,ports,new_,spares,prior⟩ :=
    put_card_runs a (by simp only [panel,a,Store.base_extend];exact mid_) base_ptr leaf_located arg handle active
  have eqA : panel a=u := by simp only [panel,a,Store.base_extend]
  rw [eqA] at ports
  have same_ (i) (hit : RankPorts i) : (panel l).reg (reg i)=input.reg (reg i) :=
    (congrFun ports i).trans (same i hit)
  have leafptr : (panel l).reg 22=.ptr r := (congrFun ports 22).trans root
  obtain ⟨state,leaf,roots⟩ := leaf_state v p fresh_ input (panel l) J r base occ
    ok.state ok.roots ext data_ leafptr same_
  have created : Occupied v dir db ids (panel l) m h frame J uMate :=
    ⟨attached,state,ok.rank.more ext,roots,ok.empty⟩
  let engine : Engine := l.base
  obtain ⟨t,k,z,K,next,d',e,js,go,finish,keep',safe,picked,commands,more,held⟩ :=
    insert_ready_runs_routed v p big room fresh_ (panel l) engine.extra created leaf
  have tmp_ := (compile makeLeaf).bank_runs (Store.extra (R:=26) (K:=6) s.base) run
  unfold input panel at tmp_;rw [Store.extend_base] at tmp_
  have bank := ((compile makeLeaf).bank 6).bank_runs (Store.extra (R:=32) (K:=3) s) tmp_
  rw [Store.extend_base] at bank
  change insertReady.Runs (engine.base.extend engine.extra) _ _ _ at go
  rw [Store.extend_base] at go
  have carry := insertReady.bank_runs (Store.extra (R:=32) (K:=3) l) go
  unfold engine at carry;rw [Store.extend_base] at carry
  have both := Routine.seq_runs 0 bank (Routine.seq_runs 0 tag carry)
  refine ⟨_,k,z,K,next,d',e,js,both.mono (by omega) ?_,?_,
    ?_,picked.before ext,?_,more,?_,new_.grow keep' (safe _ new_.1) (held _ new_.live),?_⟩
  · have u_ := run.output_size
    have l_ := tag.output_size
    change a.size≤s.size+6 at u_
    change (panel l).size≤a.size+1 at l_
    change max (s.size+6) (max (a.size+1) ((panel l).size+_+_))≤_
    omega
  · simp only [panel,Store.base_extend];exact finish
  · constructor
    intro i hi off
    obtain ⟨eq₁,outside⟩ := keep.spare _ hi off
    obtain ⟨u,rd⟩ := Finmap.mem_iff.mp hi
    have eq₂ := spares i (Finmap.mem_of_lookup_eq_some (eq₁.trans rd)) outside
    obtain ⟨eq₃,ext_⟩ := keep'.spare i
      (Finmap.mem_of_lookup_eq_some (eq₂.trans (eq₁.trans rd))) outside
    exact ⟨eq₃.trans (eq₂.trans eq₁),ext_⟩
  · exact commands
  · rw [held _ new_.live,bp];exact unused
  · intro c' q other old
    have eq : dir.base q=d.base q := Function.update_of_ne other ..
    have before : Paired c' J y_ uMate dir q := old.grow keep (old.1.more ext) eq
    have ne : dir.base q≠dir.base p := by
      rw [eq,bp];exact fun bad => unused (bad ▸ old.live)
    have still := prior c' q before ne
    exact ⟨(held _ still.live).trans eq,still.grow keep' (safe _ still.1) (held _ still.live)⟩

set_option maxRecDepth 4096 in
theorem packed_tagged_kept_routed (v : Tagged hs hp j) (p : Point) (big room fresh_)
    (s : Panel) (ok : Occupied v d db ids (panel s) m w frame H mate)
    (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2)
    (arg : s.reg 32=exponent c p) (handle : s.reg 33=incidence c p)
    (active : c.line (c.tag p)) :
    let b := (v.add p big room fresh_).ret
    let price := (Journal.emitAdd v p big room fresh_).primary
    let es := (v.data.frame.add p big room fresh_).data.primary.births
    ∃t k z K next d' e js,
      taggedInsert.Runs s t (2121*(j+1)+79828*price+668) (s.size+328*price+13) ∧
      Occupied b d' e js (panel t) k z frame K next ∧ Spared H w mate K z next ∧
      Routed v b db e m k H K (t.reg 8) ∧ Group.Native.Commands d' K (t.reg 19) (added p es) ∧
      db.Extends e ∧ Paired c K z next d' p ∧
      (∀c' a,a≠p → Paired c' H w mate d a →
        d'.base a=d.base a ∧ Paired c' K z next d' a) := by
  obtain ⟨t,k,z,K,next,d',e,js,go,finish,keep,picked,commands,more,_,new_,old⟩ :=
    packed_tagged_fresh v p big room fresh_ s ok x y arg handle active
  exact ⟨t,k,z,K,next,d',e,js,go,finish,keep,picked,commands,more,new_,old⟩

set_option maxRecDepth 4096 in
theorem packed_tagged_kept_selected (v : Tagged hs hp j) (p : Point) (big room fresh_)
    (s : Panel) (ok : Occupied v d db ids (panel s) m w frame H mate)
    (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2)
    (arg : s.reg 32=exponent c p) (handle : s.reg 33=incidence c p)
    (active : c.line (c.tag p)) :
    let b := (v.add p big room fresh_).ret
    let price := (Journal.emitAdd v p big room fresh_).primary
    let es := (v.data.frame.add p big room fresh_).data.primary.births
    ∃t k z K next d' e js,
      taggedInsert.Runs s t (2121*(j+1)+79828*price+668) (s.size+328*price+13) ∧
      Occupied b d' e js (panel t) k z frame K next ∧ Spared H w mate K z next ∧
      Picked v b e (t.reg 8) ∧ Group.Native.Commands d' K (t.reg 19) (added p es) ∧
      db.Extends e ∧ Paired c K z next d' p ∧
      (∀c' a,a≠p → Paired c' H w mate d a →
        d'.base a=d.base a ∧ Paired c' K z next d' a) := by
  obtain ⟨t,k,z,K,next,d',e,js,run,finish,keep,selection,rest⟩ :=
    packed_tagged_kept_routed v p big room fresh_ s ok x y arg handle active
  exact ⟨t,k,z,K,next,d',e,js,run,finish,keep,selection.picked,rest⟩

set_option maxRecDepth 4096 in
theorem packed_tagged_kept (v : Tagged hs hp j) (p : Point) (big room fresh_)
    (s : Panel) (ok : Occupied v d db ids (panel s) m w frame H mate)
    (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2)
    (arg : s.reg 32=exponent c p) (handle : s.reg 33=incidence c p)
    (active : c.line (c.tag p)) :
    let b := (v.add p big room fresh_).ret
    let price := (Journal.emitAdd v p big room fresh_).primary
    let es := (v.data.frame.add p big room fresh_).data.primary.births
    ∃t k z K next d' e js,
      taggedInsert.Runs s t (2121*(j+1)+79828*price+668) (s.size+328*price+13) ∧
      Occupied b d' e js (panel t) k z frame K next ∧ Spared H w mate K z next ∧
      Group.Native.Commands d' K (t.reg 19) (added p es) ∧
      db.Extends e ∧ Paired c K z next d' p ∧
      (∀c' a,a≠p → Paired c' H w mate d a →
        d'.base a=d.base a ∧ Paired c' K z next d' a) := by
  obtain ⟨t,k,z,K,next,d',e,js,run,fin,more,rem⟩ :=
    packed_tagged_kept_selected v p big room fresh_ s ok x y arg handle active
  exact ⟨t,k,z,K,next,d',e,js,run,fin,more,rem.2⟩

set_option maxRecDepth 4096 in
theorem packed_tagged (v : Tagged hs hp j) (p : Point) (big room fresh_)
    (s : Panel) (ok : Occupied v d db ids (panel s) m w frame H mate)
    (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2)
    (arg : s.reg 32=exponent c p) (handle : s.reg 33=incidence c p)
    (active : c.line (c.tag p)) :
    let b := (v.add p big room fresh_).ret
    let price := (Journal.emitAdd v p big room fresh_).primary
    let es := (v.data.frame.add p big room fresh_).data.primary.births
    ∃t k z K next d' e js,
      taggedInsert.Runs s t (2121*(j+1)+79828*price+668) (s.size+328*price+13) ∧
      Occupied b d' e js (panel t) k z frame K next ∧
      Group.Native.Commands d' K (t.reg 19) (added p es) ∧
      db.Extends e ∧ Paired c K z next d' p ∧
      (∀c' a,a≠p → Paired c' H w mate d a →
        d'.base a=d.base a ∧ Paired c' K z next d' a) := by
  obtain ⟨t,k,z,K,next,d',e,js,run,fin,_,rem⟩ :=
    packed_tagged_kept v p big room fresh_ s ok x y arg handle active
  exact ⟨t,k,z,K,next,d',e,js,run,fin,rem⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
