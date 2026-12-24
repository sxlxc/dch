module

public import DCH.Merger.Machine.SourceRows
import Mathlib.Tactic

/-! Relate the predecessor fields and source bits produced by both physical
passes to the geometry of the corresponding strict convex chains. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SourceRows
open Set PointerMachine FingerTree.Code
open scoped Classical

def address (xs : List Cell) (p : Point) := ((xs.find? (fun q => decide (q.point=p))).map Cell.addr).getD 0

theorem address_eq {xs : List Cell} (nd : (xs.map Cell.point).Nodup) {q : Cell} (mem : q ∈ xs) :
    address xs q.point=q.addr := by
  induction xs with
  | nil => simp at mem
  | cons h t ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl|hq
    · simp [address]
    · have ne : h.point ≠ q.point := fun e => absent (e ▸ List.mem_map_of_mem (f:=Cell.point) hq)
      simpa [address,List.find?,ne] using ih nd hq

theorem points_unique {I : Inputs} {A B : List Cell} (legal : I.Legal) (dis : Disjoint I.left.toFinset I.right.toFinset)
    (a : A.map Cell.point=I.left) (b : B.map Cell.point=I.right) : ((A++B).map Cell.point).Nodup := by
  rw [List.map_append,a,b,List.nodup_append]
  refine ⟨?_,?_,?_⟩
  · exact legal.1 ▸ (upperChain_increasing _).imp (fun lt e => lt.ne (congrArg Prod.fst e))
  · exact legal.2 ▸ (upperChain_increasing _).imp (fun lt e => lt.ne (congrArg Prod.fst e))
  · intro p hp q hq eq
    exact Finset.disjoint_left.mp dis (List.mem_toFinset.mpr hp) (eq ▸ List.mem_toFinset.mpr hq)

theorem Rows.at_cut {h d prev} (pre post : List Cell) (q : Cell) (rows : Rows h d prev (pre++q::post)) :
    Marked h d q ((pre.getLast?.map (fun p => Word.ptr p.addr)).getD prev) := by
  induction pre generalizing prev with
  | nil => exact rows.1
  | cons x xs ih =>
    have res := ih rows.2
    cases xs with
    | nil => simpa using res
    | cons y ys => simpa [List.getLast?_cons_cons,List.getLast?_eq_some_getLast (l:=y::ys) (by simp)] using res

def SourceInfo (h : Storage) (I : Inputs) (loc : Point → ℕ) (p : Point) :=
  ∃ prev, Marked h (chooseSide I p) ⟨loc p,0,p⟩ (Publish.encode loc prev) ∧
    Publish.Previous (upperVertices (I.side (chooseSide I p)).toFinset) p prev

theorem sourceInfo {h : Storage} {I : Inputs} {A B : List Cell} (legal : I.Legal)
    (dis : Disjoint I.left.toFinset I.right.toFinset) (a : A.map Cell.point=I.left) (b : B.map Cell.point=I.right)
    (ra : Rows h false .nil A) (rb : Rows h true .nil B) {q : Cell} (mem : q ∈ A++B) :
    SourceInfo h I (address (A++B)) q.point := by
  let loc := address (A++B)
  have un := points_unique legal dis a b
  have addr (x : Cell) (mem : x ∈ A++B) : loc x.point=x.addr := address_eq un mem
  have one (D : List Cell) (d : Bool) (inD : q ∈ D) (sub : D ⊆ A++B)
      (data : Rows h d .nil D) (side : I.side d=D.map Cell.point) (chosen : chooseSide I q.point=d)
      (canonical : D.map Cell.point=UpperChain (I.side d).toFinset) : SourceInfo h I loc q.point := by
    obtain ⟨pre,post,cut⟩ := List.append_of_mem inD
    have visible : UpperChain (I.side d).toFinset=pre.map Cell.point++q.point::post.map Cell.point := by simp [←canonical,cut]
    have marks := Rows.at_cut pre post q (cut ▸ data)
    let prev := (pre.map Cell.point).getLast?
    refine ⟨prev,?_,?_⟩
    · rw [chosen]
      have prevEq : Publish.encode loc prev = (pre.getLast?.map (fun p => Word.ptr p.addr)).getD .nil := by
        simp only [prev,Publish.encode,List.getLast?_map,Option.map_map]
        cases eq : pre.getLast? with
        | none => rfl
        | some v =>
          have vm := List.mem_of_getLast? eq
          simp [addr v (sub (cut ▸ List.mem_append_left _ vm))]
      change Marked h d ⟨loc q.point,0,q.point⟩ _
      simpa only [Marked,addr q mem,prevEq] using marks
    · rw [chosen]
      exact Publish.previous_of_cut visible
  rcases List.mem_append.mp mem with left|right
  · have p : q.point ∈ I.left := a ▸ List.mem_map_of_mem (f:=Cell.point) left
    exact one A false left (fun _ hx => List.mem_append_left _ hx) ra a.symm
      (by simp [chooseSide,p]) (a.trans legal.1)
  · have p : q.point ∈ I.right := b ▸ List.mem_map_of_mem (f:=Cell.point) right
    have no : q.point ∉ I.left := fun hl => Finset.disjoint_left.mp dis (List.mem_toFinset.mpr hl) (List.mem_toFinset.mpr p)
    exact one B true right (fun _ hx => List.mem_append_right _ hx) rb b.symm
      (by simp [chooseSide,no]) (b.trans legal.2)

theorem prepare {h : Storage} {I : Inputs} {A B vs : List Cell} (legal : I.Legal)
    (dis : Disjoint I.left.toFinset I.right.toFinset) (a : A.map Cell.point=I.left) (b : B.map Cell.point=I.right)
    (ra : Rows h false .nil A) (rb : Rows h true .nil B) (chain : Chain h 5 vs)
    (sub : vs ⊆ A++B) (visible : vs.map Cell.point=I.visible) :
    BridgeTable.InputRows I (address (A++B)) h := by
  let loc := address (A++B)
  have un := points_unique legal dis a b
  have ad (x : Cell) (hx : x ∈ vs) : loc x.point=x.addr := address_eq un (sub hx)
  have inp (x : Cell) (hx : x ∈ vs) := sourceInfo legal dis a b ra rb (sub hx)
  have headEq (xs : List Cell) (inc : xs ⊆ vs) :
      BridgeTable.head loc ((xs.map Cell.point).map (SourceTag.ofPoint I))=head xs := by
    cases xs with
    | nil => rfl
    | cons q qs => simp [BridgeTable.head,Publish.encode,SourceTag.ofPoint,head,ad _ (inc List.mem_cons_self)]
  have stream (xs : List Cell) (c : Chain h 5 xs) (inc : xs ⊆ vs) :
      BridgeTable.Stream h loc ((xs.map Cell.point).map (SourceTag.ofPoint I)) := by
    induction xs with
    | nil => trivial
    | cons q qs ih =>
      have qm := inc List.mem_cons_self
      obtain ⟨prev,⟨_,m3,m4⟩,_⟩ := inp _ qm
      obtain ⟨row,lk,_,next,_,tail⟩ := c
      have l : (!chooseSide I q.point)=decide (q.point∈I.left) := by simp [chooseSide]
      have r : chooseSide I q.point=decide (q.point∈I.right) := by
        have src := List.mem_append.mp (sub qm)
        by_cases yes : q.point ∈ I.left
        · have no : q.point ∉ I.right := fun v => Finset.disjoint_left.mp dis (List.mem_toFinset.mpr yes) (List.mem_toFinset.mpr v)
          simp [chooseSide,yes,no]
        · have yesR : q.point ∈ I.right := b ▸ List.mem_map_of_mem (f:=Cell.point) (src.resolve_left (fun v => yes (a ▸ List.mem_map_of_mem (f:=Cell.point) v)))
          simp [chooseSide,yes,yesR]
      change FingerTree.Code.read h (loc q.point) 3=some (BridgeTable.flag (loc q.point) (!chooseSide I q.point)) at m3
      change FingerTree.Code.read h (loc q.point) 4=some (BridgeTable.flag (loc q.point) (chooseSide I q.point)) at m4
      rw [ad _ qm] at m3 m4
      refine ⟨row,?_,?_,?_,?_,ih tail (fun _ mem => inc (.tail _ mem))⟩
      · change h.lookup (loc q.point)=some row
        rw [ad _ qm,lk]
      · exact next.trans (headEq qs (fun _ mem => inc (.tail _ mem))).symm
      · change row 3=BridgeTable.flag (loc q.point) (decide (q.point∈I.left))
        rw [ad _ qm]
        simpa [FingerTree.Code.read,lk,l] using m3
      · change row 4=BridgeTable.flag (loc q.point) (decide (q.point∈I.right))
        rw [ad _ qm]
        simpa [FingerTree.Code.read,lk,r] using m4
  refine ⟨?_,visible ▸ stream vs chain (List.Subset.refl _),?_⟩
  · intro p hp q hq eq
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (visible ▸ mem_upperChain.mpr hp : p ∈ vs.map Cell.point)
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (visible ▸ mem_upperChain.mpr hq : q ∈ vs.map Cell.point)
    have same : u.addr=v.addr := (ad _ hu).symm.trans (eq.trans (ad _ hv))
    have get (x : Cell) (hx : x ∈ vs) := StaticCreate.read_cell (s:=⟨StaticCreate.program.createLabel,fun _ => .nil,h⟩) chain hx
    exact Option.some.inj ((get _ hu).2.symm.trans (same ▸ (get _ hv).2))
  · intro p hp
    obtain ⟨q,mem,rfl⟩ := List.mem_map.mp (visible ▸ hp : p ∈ vs.map Cell.point)
    obtain ⟨prev,marks,correct⟩ := inp q mem
    exact ⟨prev,marks.1,correct⟩

end DCH.Merger.Physical.SourceRows
