module

public import DCH.Merger.Machine.LiveSpace
public import DCH.Merger.Machine.RetainedRun
import Mathlib.Tactic

/-! Coordinate-preserving renewal of an occurrence rewrites the
corresponding source and table entries without changing the set of public
handles or their order. Copies of a point with distinct shells retain
their own caller base. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Retained
open PointerMachine FingerTree.Code SourceSplice Alignment Register Creation
open scoped Classical

def change (old x v : Cell) := if v.addr=old.addr then Rebase.withBase v x else v
@[simp] theorem change_point (old x v : Cell) : (change old x v).point=v.point := by unfold change; split <;> rfl
@[simp] theorem change_addr (old x v : Cell) : (change old x v).addr=v.addr := by unfold change; split <;> rfl

def group (old x : Cell) : Group → Group
  | .left v => .left (change old x v)
  | .right v => .right (change old x v)
  | .both u v => .both (change old x u) (change old x v)

def item (old x : Cell) (e : Item) : Item := ⟨group old x e.group,e.addr⟩

@[simp] theorem primary (old x : Cell) (e : Item) : (item old x e).group.primary.point=e.group.primary.point := by
  rcases e with ⟨g,a⟩;cases g <;> simp [item,group,Group.primary]

theorem owner (old x : Cell) (e : Item) (d : Bool) :
    (item old x e).group.owners.atSide d=(e.group.owners.atSide d).map (change old x) := by
  rcases e with ⟨g,a⟩;cases g <;> cases d <;> rfl

theorem locate_same (old x : Cell) (es : List Item) (p : Point) : locate (es.map (item old x)) p=locate es p := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons]
    by_cases yes : e.group.primary.point=p
    · have y : (item old x e).group.primary.point=p := (primary ..).trans yes
      simp only [locate,List.find?,yes,y,decide_true]; rfl
    · have no : (item old x e).group.primary.point≠p := by simpa using yes
      simpa only [locate,List.find?,no,yes,decide_false] using ih

theorem side_map (old x : Cell) (es : List Item) (d : Bool) :
    (es.map (item old x)).filterMap (fun e => e.group.owners.atSide d)=
      (es.filterMap (fun e => e.group.owners.atSide d)).map (change old x) := by
  induction es with
  | nil => rfl
  | cons e es ih => cases hv : e.group.owners.atSide d <;> simp [owner,hv,ih]

@[simp] theorem points_map (old x : Cell) (xs : List Cell) :
    (xs.map (change old x)).map Cell.point=xs.map Cell.point := by simp [Function.comp_def]

@[simp] theorem addrs_map (old x : Cell) (xs : List Cell) :
    (xs.map (change old x)).map Cell.addr=xs.map Cell.addr := by simp [Function.comp_def]

theorem final_read {h : Storage} {d : Bool} {a b : ℕ} {old x : Cell} {other : Option Cell} {c : Cell}
    (pick : preferred (ownership d old x other) b=some c) (i : ℕ) (f : Fin 9) (packet : i≠x.addr)
    (base : Rebase.keepBase old x (guard other) ∨ i≠old.base) (source : i≠old.addr ∨ f≠0) (hand : i≠a ∨ f≠0) :
    FingerTree.Code.read (finalHeap h d a b old x other) i f=FingerTree.Code.read h i f := by
  rw [finalHeap,pick]
  exact (read_set_other _ _ _ _ _ _ hand).trans (renew_read h old x other i f packet base source)

theorem final_size {h : Storage} {d : Bool} {a b : ℕ} {old x : Cell} {other : Option Cell} {c : Cell}
    (pick : preferred (ownership d old x other) b=some c) (data : HasPayload h old) (input : HasPayload h x) :
    (finalHeap h d a b old x other).keys.card+(if Rebase.keepBase old x (guard other) then 1 else 2)=h.keys.card := by
  obtain ⟨_,lk,_⟩ := fetch input.1
  obtain ⟨_,lb,_,_⟩ := data.2
  have shell : x.addr∈h.keys := Finmap.mem_of_lookup_eq_some lk
  have br : old.base∈h.keys.erase x.addr := Finset.mem_erase.mpr ⟨base_not_shell data.2 input,Finmap.mem_of_lookup_eq_some lb⟩
  have sz := Finset.card_erase_add_one shell
  have sz2 := Finset.card_erase_add_one br
  by_cases keep : Rebase.keepBase old x (guard other) <;>
    simp [finalHeap,pick,resulting,Rebase.renew,keep,set_keys,Finmap.keys_erase] <;> omega

end DCH.Merger.Physical.SharedHandle.Retained
