module

public import DCH.Hull.ChartSlotCardLink
import Mathlib.Tactic

/-! Charge the fresh row, three base reads and six writes that attach point metadata to the private release spine. -/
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

open Merger.Physical.BridgeCode (Script Atom ops)
open Buckets (Config)
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row.ofPoint)

variable {c : Config} {p : Point} {k : Rows 6} {K : Rows 9} {next : ℕ → ℕ}
  {d' : JoinDelete.Physical.Directory}

def Paired (c : Config) (H : Rows 9) (w : Rows 6) (mate : ℕ → ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) : Prop :=
  Located d H p ∧ ∃u i,w.lookup (d.base p)=some u ∧ u 5=.ptr i ∧
    Group.Writer.Card c w i p ∧ Outside H mate i

theorem Paired.tagged (ok : Paired c H w mate d p) : Group.Writer.TaggedBase c w d p := by
  obtain ⟨_,u,i,rd,link,card,_⟩ := ok
  exact ⟨u,i,rd,link,by rw [Group.Writer.mask_nil];exact card⟩

theorem Paired.grow (ok : Paired c H w mate d p) (keep : Kept H w mate K k next)
    (loc : Located d K p) (same : d'.base p=d.base p) : Paired c K k next d' p := by
  obtain ⟨_,u,i,rd,link,⟨active,item,found,more⟩,out⟩ := ok
  obtain ⟨v,hit,old⟩ := keep.link _ _ rd
  obtain ⟨kept,free⟩ := keep.spare _ (Finmap.mem_of_lookup_eq_some found) out
  unfold Paired Located
  rw [same]
  exact ⟨loc,v,i,hit,old.trans link,⟨active,_,kept.trans found,more⟩,free⟩

theorem Paired.attached {i b : ℕ} {row item : Slot.Row}
    (ok : Paired c H w mate d p) (add : Attached w k b i row item)
    (live : b∈H) (other : d.base p≠b) : Paired c H k mate d p := by
  obtain ⟨loc,u,z,rd,link,⟨active,v,found,more⟩,outside⟩ := ok
  have ne : z≠b := fun e => outside.1 (e.symm ▸ live)
  exact ⟨loc,u,z,(add.old (Finmap.mem_of_lookup_eq_some rd) other).trans rd,link,
    ⟨active,v,(add.old (Finmap.mem_of_lookup_eq_some found) ne).trans found,more⟩,outside⟩

abbrev Panel := PointerMachine.Store (((24+2)+6)+3) 6
abbrev Controller35 := Routine (((24+2)+6)+3) 6
abbrev panel (s : Panel) : Host 24 := Store.base (K:=6) (Store.base (R:=26+6) (K:=3) s)

def exponent (c : Config) (p : Point) : Word :=
  .scalar (IntervalTree.Sentinels.Symbolic.RecordKeys.Row.ofPoint c.tag p).exponent
def incidence (c : Config) (p : Point) : Word :=
  .ptr (c.registry.nodes.address (.line (c.tag p)))

def cardText : Script 35 6 := ops [
  .read 3 0 34,.write 24 0 34,.read 3 1 34,.write 24 1 34,
  .write 24 2 32,.write 24 3 33,.read 3 5 34,.write 24 5 34,.write 3 5 24]

def putCard : Controller35 :=
  .seq 0 (Arena.blankPtr (R:=31) (F:=4) 24) (cardText.code 0)

def metadata (c : Config) (p : Point) (old : Word) : Slot.Row :=
  ![.scalar p.1,.scalar p.2,exponent c p,incidence c p,.nil,old]

def changed (s : Panel) (i : ℕ) (old : Word) (k : Rows 6) : Panel :=
  ⟨Function.update (Function.update s.reg 24 (.ptr i)) 34 old,k⟩

theorem write_card (s : Panel) {i b : ℕ} {row : Slot.Row}
    (start : s.reg 3=.ptr b) (rd : s.heap.lookup b=some row) (free : i∉s.heap)
    (x : row 0=.scalar p.1) (y : row 1=.scalar p.2)
    (arg : s.reg 32=exponent c p) (handle : s.reg 33=incidence c p) :
    let u : Panel := ⟨Function.update s.reg 24 (.ptr i),s.heap.insert i (fun _ => .nil)⟩
    let k := (s.heap.insert i (metadata c p (row 5))).insert b (Function.update row 5 (.ptr i))
    cardText.exec u=some (changed s i (row 5) k) := by
  have ne : b≠i := fun eq => free (eq ▸ Finmap.mem_of_lookup_eq_some rd)
  have item : Function.update (Function.update (Function.update (Function.update
      (Function.update (fun _ : Fin 6 => Word.nil) 0 (.scalar p.1)) 1 (.scalar p.2))
      2 (exponent c p)) 3 (incidence c p)) 5 (row 5)=metadata c p (row 5) := by
    funext f;fin_cases f <;> rfl
  simp [cardText,ops,Script.exec,Atom.exec,Store.put,changed,start,rd,ne,
    Finmap.lookup_insert_of_ne,x,y,arg,handle,item]

theorem put_card_runs (s : Panel)
    (start : Start (panel s) w frame H mate) (ptr : s.reg 3=.ptr (d.base p))
    (loc : Located d H p)
    (arg : s.reg 32=exponent c p) (handle : s.reg 33=incidence c p)
    (active : c.line (c.tag p)) :
    ∃t k,putCard.Runs s t 20 (s.size+1) ∧ Start (panel t) k frame H mate ∧
      (panel t).reg ∘ reg=(panel s).reg ∘ reg ∧
      Paired c H k mate d p ∧
      (∀i∈w,Outside H mate i → k.lookup i=w.lookup i) ∧
      ∀c' q,Paired c' H w mate d q → d.base q≠d.base p → Paired c' H k mate d q := by
  let b := d.base p
  obtain ⟨v,hit,x,y⟩ := loc
  obtain ⟨row,read_,fields⟩ := (start.data.heap.at_ _ _ hit).low
  have ex : row 0=.scalar p.1 := (fields 0).trans x
  have ey : row 1=.scalar p.2 := (fields 1).trans y
  have eq : s.heap=w ∪ frame := start.data.union
  have rd : s.heap.lookup b=some row := by
    rw [eq,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some read_),read_]
  let i := s.heap.keys.sup Nat.succ
  have fresh : i∉s.heap := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) hi)
  let item := metadata c p (row 5)
  let k := (w.insert i item).insert b (Function.update row 5 (.ptr i))
  let u : Panel := ⟨Function.update s.reg 24 (.ptr i),s.heap.insert i (fun _ => .nil)⟩
  let t := changed s i (row 5) (k ∪ frame)
  have ev : cardText.exec u=some t := by
    have same : k ∪ frame=(s.heap.insert i item).insert b (Function.update row 5 (.ptr i)) := by
      rw [eq,Finmap.insert_union,Finmap.insert_union]
    unfold t;rw [same];exact write_card s ptr rd fresh ex ey arg handle
  rw [eq,Finmap.mem_union,not_or] at fresh
  have add : Attached w k b i row item := ⟨read_,fresh.1,rfl,rfl⟩
  have alloc_ : (Arena.blankPtr (R:=31) (F:=4) 24).Runs s u 1 (s.size+1) :=
    Arena.blankPtr_runs s 24
  have run := Routine.seq_runs 0 alloc_ (cardText.sound 0 ev).1
  have ports : (panel t).reg ∘ reg=(panel s).reg ∘ reg := by
    funext j;fin_cases j <;> rfl
  refine ⟨t,k,run.mono le_rfl (max_le le_rfl alloc_.output_size),
    ⟨ports.symm ▸ start.ready,rfl,add.disjoint start.data.disjoint fresh.2,
      add.release start.data.release,add.packed start.data.heap,fun _ => rfl⟩,ports,
    ⟨⟨v,hit,x,y⟩,_,i,add.lookup_base,Function.update_self ..,
      ⟨active,_,add.lookup_card,rfl,rfl,rfl,rfl⟩,start.data.heap.outside fresh.1⟩,?_,?_⟩
  · intro a ha off
    exact add.old ha (fun eq => off.1 (eq.symm ▸ Finmap.mem_of_lookup_eq_some hit))
  intro _ q paired ne
  exact paired.attached add (Finmap.mem_of_lookup_eq_some hit) ne

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
