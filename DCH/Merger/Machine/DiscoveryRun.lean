module

public import DCH.Merger.Machine.DiscoveryState
import Mathlib.Tactic

/-! From the public handle and marshalled packet, discover and register
every fresh occurrence by a single linked machine. The output restores
the original arguments for the public source splice. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Discovery
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice Alignment Register Creation
open scoped Classical

structure Registered (m n : Memory) (d : Bool) (dir handle : ℕ) (xs : List Cell) (src : Cell → Option Old) (ids : Cell → ℕ) : Prop where
  rows : ∀ q∈xs, Installed n.heap d dir q ((src q).map Old.cell) (ids q) (base q (src q)) (mark (src q))
  shared : ∀ q∈xs, ∀ z, src q=some z → ids q=z.handle
  unique : (xs.map ids).Nodup
  fresh : ∀ q∈xs, src q=none → ids q∉m.heap.keys
  patch : Patch m.heap n.heap ([dir]++xs.map Cell.addr++touched src xs)
  size : n.heap.keys.card=m.heap.keys.card+newCount src xs
  handleArg : n.regs 0=.ptr handle
  packetArg : n.regs 1=head xs
  directory : n.regs 9=.ptr dir
  fields : ∀ i f w, i∉xs.map Cell.addr → i∉touched src xs → (i≠dir ∨ f≠5 ∧ f≠6) →
    FingerTree.Code.read m.heap i f=some w → FingerTree.Code.read n.heap i f=some w

  auxiliary : ∀ i f w, i∉xs.map Cell.addr → i≠dir → f≠side d → f≠2 →
    read m.heap i f=some w → read n.heap i f=some w

theorem run {b m : Memory} {I dir l r A B es} (st : Ready b I dir l r A B es)
    (d : Bool) (p : Point) (xs : List Cell) (edit : LegalReplace I d p (xs.map Cell.point)) (gone : p∉xs.map Cell.point)
    (ex : Extends b.heap m.heap) (new_ : ∀ a∈xs.map Cell.addr, a∉b.heap.keys)
    (cx : Chain m.heap 1 xs) (arg : m.regs 0=.ptr (locate es p)) (pkt : m.regs 1=head xs) (root : m.regs 9=.ptr dir) :
    let ys := cells (!d) A B
    let src := oldAt I es ys
    ∃ n ids, ∃ tail : List Cell, tail.IsSuffix ys ∧ (xs=[] → tail=ys) ∧
      (program d).Runs m n (38*xs.length+6*(ys.length-tail.length)+18) (m.heap.keys.card+newCount src xs) ∧
      Registered m n d dir (locate es p) xs src ids := by
  let ys := cells (!d) A B
  let src := oldAt I es ys
  let handle_ := locate es p
  let s := saved m dir handle_ xs ys
  obtain ⟨header,first,opposite,order⟩ := inputs st d ex
  obtain ⟨start,finger,par,hdl,data,ks⟩ := save d m root arg pkt header first
  have saved_ := stash_patch m.heap dir handle_ (head xs)
  have sorted := increasing st.legal edit gone
  obtain ⟨t,tail,walk,out⟩ := Partners.scan s xs ys finger (saved_.chain cx) (saved_.chain opposite) sorted order
  have dc := dir_apart st d xs new_
  have scan : scanner.Runs s t (16*xs.length+6*(ys.length-tail.length)+1) s.heap.keys.card := walk
  let u := t.set 0 (head xs)
  have rewind_ := rewind_run t dir xs (out.parent.trans par) ((out.field dir 6 (.inr (by decide))).trans data)
  have scanPatch := discover_patch out
  have scanned : Patch m.heap t.heap ([dir]++xs.map Cell.addr) := saved_.trans scanPatch
  have pre : ∀ q∈xs, Register.Prepared u.heap d dir q (src q) := by
    intro q hq
    have written := out.marks q hq
    have same : (src q).map (fun z => z.cell.addr)=(Partners.partner q.point ys).map Cell.addr := by
      simp [src,oldAt,Option.map_map,Function.comp_def]
    refine ⟨same ▸ written,fun z hz => ?_⟩
    have fromOld := st.old_entry edit gone hq hz
    have keep (i : ℕ) (f : Fin 9) (w : Word) (nf : f≠5) (ng : f≠6) (before : FingerTree.Code.read b.heap i f=some w) :
        FingerTree.Code.read u.heap i f=some w :=
      (out.field i f (.inr nf)).trans ((unchanged _ _ _ _ _ _ (.inr ⟨nf,ng⟩)).trans (Extends.read ex before))
    obtain ⟨_,lk,_⟩ := fetch fromOld.parent
    exact ⟨Entry.copySmall fromOld keep,fun eq => new_ _ (List.mem_map_of_mem (f:=Cell.addr) hq) (eq ▸ Finmap.mem_of_lookup_eq_some lk)⟩
  have px : (xs.map Cell.point).Nodup := List.pairwise_map.mpr (sorted.imp (fun lt eq => lt.ne (congrArg Prod.fst eq)))
  have apart := st.separate_packet d xs cx.nodup px new_
  have uz : u.regs 2=.nil := by simpa [u,Memory.set,Function.update] using out.finger.zero
  have ud : u.regs 9=.ptr dir := by simpa [u,Memory.set,Function.update] using out.parent.trans par
  obtain ⟨z,ids,register,outR⟩ := Register.run d u dir xs src (by simp [u,Memory.set]) uz ud
    (scanned.chain cx) (cx.nodup.of_map _) pre apart
  have hs5 : FingerTree.Code.read u.heap dir 5=some (.ptr handle_) := (out.field _ _ (.inl dc.1)).trans hdl
  have hs6 : FingerTree.Code.read u.heap dir 6=some (head xs) := (out.field _ _ (.inr (by decide))).trans data
  have restore_ := restore_run z dir handle_ xs outR.end_.2.2 (outR.patch.outside _ _ _ dc.2 hs5) (outR.patch.outside _ _ _ dc.2 hs6)
  let n := (z.set 0 (.ptr handle_)).set 1 (head xs)
  have full := Fragment.join start (Fragment.join scan (Fragment.join rewind_ (Fragment.join register restore_)))
  have kt : t.heap.keys=m.heap.keys := out.keys.trans ks
  have ku : u.heap.keys=m.heap.keys := kt
  have kz : z.heap.keys.card=m.heap.keys.card+newCount src xs := outR.size.trans (by rw [ku])
  refine ⟨n,ids,tail,out.suffix,out.empty,full.weaken ?_ ?_,outR.entries,outR.identity,outR.distinct,?_,scanned.trans outR.patch,kz,?_,?_,?_,?_,?_⟩
  · dsimp only [ys] at *;omega
  · change max (max _ s.heap.keys.card) (max (max s.heap.keys.card t.heap.keys.card)
      (max (max t.heap.keys.card u.heap.keys.card) (max (max (u.heap.keys.card+newCount src xs) z.heap.keys.card) z.heap.keys.card)))≤m.heap.keys.card+newCount src xs
    rw [ks,kt,ku,kz]; simp
  · intro q hq absent
    simpa [ku] using outR.newIds q hq absent
  · simp [n,handle_,Memory.set,Function.update]
  · simp [n,Memory.set]
  · simpa [n,Memory.set,Function.update] using outR.end_.2.2
  · intro i f w free outside scratch before
    exact outR.patch.outside _ _ _ outside ((out.field i f (.inl free)).trans ((unchanged _ _ _ _ i f scratch).trans before))
  · intro i f w free header side_ backlink before
    exact outR.fields _ _ _ side_ backlink ((out.field i f (.inl free)).trans ((unchanged _ _ _ _ i f (.inl header)).trans before))

end DCH.Merger.Physical.SharedHandle.Discovery
