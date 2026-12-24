module

public import DCH.JoinDelete.ExtractorCache
import Mathlib.Tactic

/-! Point coordinates and disjoint ancestor records in the shared heap
survive relocation of the extractor. This covers the saved deletion pivot
and caller-owned report packets whose points also occur on the root hull. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorInstall
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice ForkPath
open scoped Classical

def Away (i : ℕ) (outer : List Cell) (low : Cell→Option ℕ) :=
  ∀ c∈outer,i≠c.addr ∧ i≠c.base ∧ low c≠some i

structure Changes (h k : Storage) (root owner : ℕ) (outer : List Cell) (low : Cell→Option ℕ) : Prop where
  rows : ∀ i,i≠root → i≠owner → Away i outer low → ∀ row,h.lookup i=some row → k.lookup i=some row
  coordinates : ∀ c,Base h c → Base k c

/-- Only the physical packet shells are private. Their stable point bases
may also occur in the root hull and the replacement leaf. -/
def HeldPacket (d : Directory) (h : Storage) (root owner : ℕ) (outer : List Cell) (low : Cell→Option ℕ)
    (ps : List Point) (w : Word) :=
  ∃ xs : List Cell,w=head xs ∧ Chain h 1 xs ∧ xs.map Cell.point=ps ∧
    (∀ c∈xs,c.base=d.base c.point) ∧ ∀ c∈xs,c.addr≠root ∧ c.addr≠owner ∧ Away c.addr outer low

theorem Changes.packet {h k root owner outer low d ps w} (chg : Changes h k root owner outer low)
    (p : HeldPacket d h root owner outer low ps w) : Packet d k ps w := by
  obtain ⟨xs,hd,chain,points,base,foreign⟩ := p
  have yes (c) (hc : c∈xs) : ∀ row,h.lookup c.addr=some row → k.lookup c.addr=some row :=
    chg.rows c.addr (foreign c hc).1 (foreign c hc).2.1 (foreign c hc).2.2
  have forward := (chain_fields chain).copy (k:=k) fun i hi => by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    obtain ⟨r,lk,_⟩ := fetch (Chain.hasPayload chain hq).1
    simp [FingerTree.Code.read,yes _ hq r lk,lk]
  exact ⟨xs,hd,build_chain xs forward (fun c hc => by
    obtain ⟨r,lk,base_⟩ := fetch (Chain.hasPayload chain hc).1
    exact ⟨by simp [FingerTree.Code.read,yes _ hc r lk,base_],chg.coordinates _ (Chain.hasPayload chain hc).2⟩),points,base⟩

theorem Changes.detached {h k root owner outer low d point slot}
    (chg : Changes h k root owner outer low) (old : Detached d h point slot)
    (r : slot≠root) (o : slot≠owner) (src : Chain h 1 outer)
    (lower : ∀ c∈outer,Lower h c (low c)) (absent : point∉outer.map Cell.point) : Detached d k point slot := by
  have free : Away slot outer low := by
    intro c mem
    have own := Chain.hasPayload src mem
    have miss : point≠c.point := fun eq => absent (eq ▸ List.mem_map_of_mem mem)
    refine ⟨fun eq => miss (shell_same old.payload own eq),Ne.symm (base_not_shell own.2 old.payload),fun eq => ?_⟩
    exact miss (shell_same (z:=⟨slot,c.base,c.point⟩) old.payload ((lower _ mem).leaf _ eq).1 rfl)
  obtain ⟨r0,lk,tag⟩ := fetch old.payload.1
  have new_ := chg.rows slot r o free _ lk
  exact ⟨⟨by simp [FingerTree.Code.read,new_,tag],chg.coordinates _ old.payload.2⟩,
    by simpa [FingerTree.Code.read,lk,new_] using old.bottom⟩

theorem Changes.parentThread {h k root owner outer low} (chg : Changes h k root owner outer low)
    (old : Thread h root outer)
    (header : ∀ f,f≠0 → FingerTree.Code.read k root f=FingerTree.Code.read h root f)
    (rows : ∀ i∈outer.map Cell.addr,∀ f,f≠3 → f≠5 → FingerTree.Code.read k i f=FingerTree.Code.read h i f) :
    Thread k root outer := by
  have front := old.forward.copy (k:=k) fun i hi => (List.mem_cons.mp hi).elim
    (fun eq => eq ▸ header 1 (by decide)) (fun mem => rows i mem 1 (by decide) (by decide))
  have back := old.backward.copy (k:=k) fun i hi => (List.mem_cons.mp hi).elim
    (fun eq => eq ▸ header 8 (by decide)) (fun mem => rows i (List.mem_reverse.mp mem) 8 (by decide) (by decide))
  exact ⟨front,back,old.unique,build_chain outer front.2 (fun c hc =>
    ⟨(rows _ (List.mem_map_of_mem hc) 0 (by decide) (by decide)).trans (Chain.hasPayload old.cells hc).1,
      chg.coordinates _ (Chain.hasPayload old.cells hc).2⟩)⟩

private theorem base_ne_node {h : Storage} {c : Cell} {node w} (base : Base h c)
    (pointer : FingerTree.Code.read h node 1=some (ptr w)) : c.base≠node := by
  obtain ⟨r,lk,_,y⟩ := base
  intro same
  rw [←same] at pointer
  cases w <;> simp [FingerTree.Code.read,lk,y,ptr] at pointer

theorem installation_changes {h k z : Storage} {root owner outer} {out : List Cell} {bound low}
    (ext : Extends h k)
    (rootHead : ∃ w,FingerTree.Code.read h root 1=some (ptr w)) (ownerHead : ∃ w,FingerTree.Code.read h owner 1=some (ptr w))
    (lower : ∀ c∈outer,Lower h c (low c)) (fresh : ∀ c∈out,c.addr∉h.keys)
    (bases : ∀ c∈out,c.base∈outer.map Cell.base)
    (parent : bound.map Binding.parent=outer.map Cell.addr) (leaf : bound.map Binding.leaf=out.map Cell.addr)
    (base : bound.map Binding.base=out.map Cell.base) (old : bound.map Binding.old=outer.map low)
    (frame : ∀ i∉root::owner::bound.flatMap Binding.rows,z.lookup i=k.lookup i)
    (coords : ∀ i f,f=0 ∨ f=1 → i≠root → i≠owner → i∉retired bound → FingerTree.Code.read z i f=FingerTree.Code.read k i f) :
    Changes h z root owner outer low := by
  constructor
  · intro i nr no away row lk
    have outside : i∉bound.flatMap Binding.rows := by
      intro hit
      rcases touched parent leaf base old hit with shell|reply|stable|⟨q,hq,lower_⟩
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp shell
        exact (away q hq).1 rfl
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp reply
        exact fresh q hq (Finmap.mem_of_lookup_eq_some lk)
      · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp stable
        obtain ⟨q,hq,eq⟩ := List.mem_map.mp (bases c hc)
        exact (away q hq).2.1 eq.symm
      · exact (away q hq).2.2 lower_
    exact (frame _ (by simp [nr,no,outside])).trans (ext _ _ lk)
  · intro c data
    obtain ⟨before,rh⟩ := rootHead
    obtain ⟨head_,oh⟩ := ownerHead
    have live : c.base∉retired bound := by
      intro hit
      obtain ⟨e,he,at_⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hit)
      have found : e.old∈outer.map low := old ▸ List.mem_map_of_mem (f:=Binding.old) he
      obtain ⟨q,hq,match_⟩ := List.mem_map.mp found
      exact base_not_shell data ((lower q hq).leaf c.base (by simpa [match_,Option.mem_def] using at_)).1 rfl
    have same (f) (hf : f=0 ∨ f=1) := coords c.base f hf (base_ne_node data rh) (base_ne_node data oh) live
    obtain ⟨r,lk,x,y⟩ := data
    have X := (same 0 (.inl rfl)).trans (show FingerTree.Code.read k c.base 0=some (.scalar c.point.1) by simp [FingerTree.Code.read,ext _ _ lk,x])
    obtain ⟨cell,lc,xx⟩ := fetch X
    exact ⟨cell,lc,xx,by simpa [FingerTree.Code.read,lc,ext _ _ lk,y] using same 1 (.inr rfl)⟩

end DCH.JoinDelete.Physical.ExtractorInstall
