module

public import DCH.Merger.Machine.RetainedGapArchive

/-! Retaining an exposed point leaves both neighbor threads and every
bridge room in place. Only the replaced shell's caller base changes. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.GapCreate
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation SharedHandle.Alignment BridgeCode Capture Retained
open scoped Classical

theorem room_at {h I A B loc room} (img : Image h I A B loc room) {p} (m : p∈(A++B).map Cell.point) : Room h loc room p := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp m
  exact (List.mem_append.mp hc).elim (fun v => img.archive.room (d:=false) v) (fun v => img.archive.room (d:=true) v)

theorem retained_image {s m n : Memory} {I dir l r A B es d old x b c} {loc : Point→ℕ} {room : Point→Bool→ℕ}
    (img : Image s.heap I A B loc room) (done_ : Done s m n I dir l r A B es d old x b c)
    (agree : ∀q∈(A++B).map Cell.point,locate es q=loc q) (priv : ∀q∈(A++B).map Cell.point,∀f,room q f∉footprint dir l r A B es)
    (base : x.base∉s.heap.keys ∨ x.base∈(A++B).map Cell.base) (root : n.regs 9=.ptr dir) :
    Image n.heap I (A.map (change old x)) (B.map (change old x)) loc room ∧
      (basesOf A B).update (basesOf (A.map (change old x)) (B.map (change old x))) I d old.point [(x.point,x.base)] ∧
      ∀q∈I.visible,∀i,read s.heap (loc q) 0=some (.ptr i) →
        (basesOf (A.map (change old x)) (B.map (change old x))).owns I q i → read n.heap (loc q) 0=some (.ptr i) := by
  let tr := change old x
  let ready := done_.ready
  have src := side_in done_.mem
  have oldPay := payload_old ready src
  have oldShell : old.addr∈footprint dir l r A B es := by
    simp only [footprint,List.mem_cons,List.mem_append];exact .inr (.inr (.inr (.inl (.inl (List.mem_map_of_mem src)))))
  have oldBase {i} (k : i∈(A++B).map Cell.base) : i∈footprint dir l r A B es := by
    simp only [footprint,List.mem_cons,List.mem_append];exact .inr (.inr (.inr (.inl (.inr k))))
  have hand {q} (mq : q∈(A++B).map Cell.point) : locate es q∈footprint dir l r A B es := by
    obtain ⟨j,hj,_,eq⟩ := ready.item mq;rw [←eq];simp [footprint,List.mem_map_of_mem (f:=Item.addr) hj]
  have live {q} (mq : q∈(A++B).map Cell.point) (f) : room q f∈s.heap.keys := (room_at img mq).resident f
  have baseRoom {q} (mq : q∈(A++B).map Cell.point) (f) : room q f≠x.base := by
    intro eq;rcases base with fresh|owned
    · exact fresh (eq ▸ live mq f)
    · exact priv q mq f (eq ▸ oldBase owned)
  have baseRoot : x.base∉[dir,l,r] := by
    intro hit;rcases base with fresh|owned
    · exact fresh (root_live ready hit)
    · exact ready.reserved hit (List.mem_append_right _ owned)
  obtain ⟨fs,post,stable⟩ := (done_.indexed root baseRoot).table
  have pts : (A.map tr++B.map tr).map Cell.point=(A++B).map Cell.point := by rw [←List.map_append];exact points_map ..
  have ids (q) (mq : q∈(A.map tr++B.map tr).map Cell.point) : locate fs q=loc q := (stable q mq).trans (agree q (pts ▸ mq))
  have off {q} (mq : q∈(A++B).map Cell.point) (f j w) (rd : read s.heap (room q f) j=some w) : read n.heap (room q f) j=some w :=
    done_.read rd (.inr (fun eq => priv _ mq f (eq ▸ oldBase (List.mem_map_of_mem (f:=Cell.base) src))))
      (.inl (fun eq => priv _ mq f (eq ▸ oldShell))) (.inl (fun eq => priv _ mq f (eq ▸ hand (List.mem_map_of_mem (f:=Cell.point) src))))
  have publicField {q} (mq : q∈(A++B).map Cell.point) {j : Fin 9} {w} (nz : j≠0) (rd : read s.heap (loc q) j=some w) : read n.heap (loc q) j=some w := by
    rw [←agree q mq] at rd ⊢
    obtain ⟨⟨_,v⟩,_⟩ := ready.indexed.refs q mq
    exact done_.read rd (.inr (Retire.base_away v.toFields oldPay.2).symm) (.inr nz) (.inr nz)
  have seen {q} (vis : q∈I.visible) : q∈(A++B).map Cell.point := by
    simpa [Inputs.points,←ready.left,←ready.right] using upperVertices_subset _ (mem_upperChain.mp vis)
  have along {i} (mi : i∈I.visible.map loc) {j : Fin 9} {w} (nz : j≠0) (rd : read s.heap i j=some w) : read n.heap i j=some w := by
    obtain ⟨q,vis,rfl⟩ := List.mem_map.mp mi;exact publicField (seen vis) nz rd
  have arc := img.archive.rebase old x (fun _ _ mq _ rd => publicField (List.mem_map_of_mem (Retained.side_in mq)) (by decide) rd)
    (fun _ _ mq => off (List.mem_map_of_mem (Retained.side_in mq)))
  have arch : SeparatedArchive I (fun g => cells g (A.map tr) (B.map tr)) n.heap loc room := by simpa only [tr,side_changed] using arc
  have index := sources_of_ready post
  have sources : SourceLinks n.heap I loc (fun d => cells d (A.map tr) (B.map tr)) :=
    ⟨index.points,fun d z mz => ids _ (List.mem_map_of_mem (Retained.side_in mz)) ▸ index.owner d z mz,index.adjacent⟩
  refine ⟨⟨⟨sources,⟨links_transfer img.public_.neighbors.forward (fun _ mi _ => along mi (by decide)),
    links_transfer img.public_.neighbors.backward (fun _ mi _ => along (by simpa using mi) (by decide))⟩,?_,
    dir,l,r,fs,n.regs,post,ids⟩,⟨dir,l,r,fs,n.regs,post,ids,?_⟩,arch,pts ▸ img.unique,?_,?_⟩,done_.bases post,?_⟩
  · intro q vis;obtain ⟨v,rd,geom⟩ := img.public_.bridges q vis;exact ⟨v,publicField (seen vis) (by decide) rd,geom⟩
  · intro q mq f hit
    have prior : q∈(A++B).map Cell.point := pts ▸ mq
    have outside := priv q prior f
    simp only [footprint,List.mem_cons,List.mem_append] at hit
    rcases hit with hd|hl|hr|(sh|ba)|name
    · exact outside (by simp [footprint,hd])
    · exact outside (by simp [footprint,hl])
    · exact outside (by simp [footprint,hr])
    · rw [←List.map_append,addrs_map] at sh
      exact outside (by simp only [footprint,List.mem_cons,List.mem_append];exact .inr (.inr (.inr (.inl (.inl sh)))))
    · rw [←List.map_append] at ba
      obtain ⟨v,mv,eq⟩ := List.mem_map.mp ba;obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mv
      by_cases replaced : z.addr=old.addr
      · exact baseRoom prior f (by simpa [tr,Retained.change,replaced,Rebase.withBase] using eq.symm)
      · have same : (tr z).base=z.base := by simp [tr,Retained.change,replaced]
        exact outside ((eq.symm.trans same) ▸ oldBase (List.mem_map_of_mem (f:=Cell.base) mz))
    · obtain ⟨z,mz,eq⟩ := List.mem_map.mp name
      have coord := List.mem_map_of_mem (f:=Cell.point) (post.primary_in mz)
      have i := (locate_mem post.points mz).symm.trans (stable _ coord)
      exact outside ((eq.symm.trans i) ▸ hand (pts ▸ coord))
  · intro q mq hid
    have owned : q∈(A++B).map Cell.point := by simpa [Inputs.points,←ready.left,←ready.right] using mq
    exact publicField owned (by decide) (img.hidden q mq hid)
  · intro q mq f idx;exact off (pts ▸ mq) _ _ _ (img.equalities q (pts ▸ mq) f idx)
  · intro q vis i;rw [←agree q (seen vis)];exact fun prev owns => done_.preserves vis prev owns post

end DCH.Merger.Physical.PaperReplace.GapCreate
